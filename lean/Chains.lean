import Linkage
namespace Chains
open Linkage
variable {V C : Type}
inductive N (V C : Type) where
 | base (x : V)
 | mid (x y : V) (word tail : List C)
open N
def pos (x y : V) (w : List C) : List C → N V C
 | [] => base y
 | a::r => mid x y w (a::r)
variable (H : C → C → Prop) (F : V → V → List C → Prop)
inductive Run : C → List C → C → Prop where
 | nil : Run a [] a
 | add : H a b → Run b w c → Run a (b::w) c

inductive Edge : N V C → N V C → C → Prop where
 | first : F x y (f::r) → Edge (base x) (pos x y (f::r) r) f
 | next : Edge (mid x y w (f::r)) (pos x y w r) f

-- Start just after the input arc. Stop just before the output arc.
inductive Raw (z : V) (b : C) : C → N V C → List (N V C) → Prop where
 | endp : H h b → Raw z b h (base z) [base z]
 | step : Edge F u v f → H h f → u ∉ l → Raw z b f v l → Raw z b h u (u::l)
inductive Core (z : V) (b : C) : C → V → List V → Prop where
 | endp : H h b → Core z b h z [z]
 | step : F x y (f::r) → Run H h (f::r) k → x ∉ l → Core z b k y l → Core z b h x (x::l)

variable {H F} {x y z u v : V} {a b h k f : C} {w r : List C} {l : List (N V C)}
theorem peel (t : Raw H F z b h (pos x y w r) l) :
    ∃ k l', Run H h r k ∧ Raw H F z b k (base y) l' ∧
       l'.length ≤ l.length ∧ ∀ d, d ∈ l' → d ∈ l := by
  induction r generalizing h l with
  | nil => exact ⟨_,_,.nil,t,Nat.le_refl _,fun _ m => m⟩
  | cons c r ih =>
    simp only [pos] at t
    cases t with
    | step e ok _ tail =>
      cases e
      obtain ⟨d,L,p,q,n,sub⟩ := ih tail
      exact ⟨d,L,.add ok p,q,by simp; omega,fun _ m => List.mem_cons_of_mem _ (sub _ m)⟩

theorem compress (t : Raw H F z b h (base x) l) :
    ∃ vs, Core H F z b h x vs ∧ ∀ d, d ∈ vs → base d ∈ l := by
  generalize e : l.length = n
  induction n using Nat.strongRecOn generalizing x l h with
  | ind n ih =>
    cases t with
    | endp ok => exact ⟨_,.endp ok,by simp⟩
    | step arc ok fresh tail =>
      cases arc with
      | first m =>
        obtain ⟨d,L,p,q,nl,sub⟩ := peel tail
        obtain ⟨vs,t,sub'⟩ := ih L.length (by simp at e; omega) q rfl
        exact ⟨_,.step m (.add ok p) (fun a => fresh (sub _ (sub' _ a))) t,
          by simp only [List.mem_cons]; grind⟩

def owner : N V C → V
 | base d => d
 | mid d _ _ _ => d

theorem fill (x : V) (w : List C) (p : Run H h r k)
    (t : Raw H F z b k (base y) l) (fresh : ∀ d, d ∈ l → owner d ≠ x) :
    ∃ ls, Raw H F z b h (pos x y w r) ls ∧
      ∀ d, d ∈ ls → d ∈ l ∨ ∃ r', d = mid x y w r' ∧ r'.length ≤ r.length := by
  induction p with
  | nil => exact ⟨_,t,fun _ m => .inl m⟩
  | @add h f r k ok _ ih =>
    obtain ⟨ls,q,cover⟩ := ih t
    have n : mid x y w (f::r) ∉ ls := by
      intro m
      rcases cover _ m with a|⟨r',e,sz⟩
      · exact fresh _ a rfl
      cases e
      simp at sz; omega
    refine ⟨_,.step .next ok n q,?_⟩
    intro d a
    rcases List.mem_cons.mp a with rfl|m
    · exact .inr ⟨_,rfl,Nat.le_refl _⟩
    rcases cover _ m with e|⟨r',e,sz⟩
    · exact .inl e
    exact .inr ⟨_,e,by simp; omega⟩

theorem expand {vs} (t : Core H F z b h x vs) :
    ∃ ls, Raw H F z b h (base x) ls ∧ ∀ d, d ∈ ls → owner d ∈ vs := by
  induction t with
  | endp ok => exact ⟨_,.endp ok,by simp [owner]⟩
  | @step x y f r k _ vs m run fresh _ ih =>
    obtain ⟨l,t,sub⟩ := ih
    cases run with
    | add ok p =>
      obtain ⟨ls,q,cov⟩ := fill x (f::r) p t (by
        intro d a e
        exact fresh (e ▸ sub d a))
      have n : base x ∉ ls := by
        intro a
        rcases cov _ a with u|⟨_,e,_⟩
        · exact fresh (sub _ u)
        cases e
      refine ⟨_,.step (.first m) ok n q,?_⟩
      intro d a
      rcases List.mem_cons.mp a with rfl|h
      · simp [owner]
      rcases cov _ h with u|⟨_,rfl,_⟩
      · exact List.mem_cons_of_mem _ (sub _ u)
      simp [owner]

theorem final_same {a' k'} (p : Run H h (f::r) k) (q : Run H a' (f::r) k') :
    k = k' := by
  induction r generalizing h a' f with
  | nil => cases p with | add _ p => cases q with | add _ q => cases p; cases q; rfl
  | cons _ _ ih => cases p with | add _ p => cases q with | add _ q => exact ih p q

structure Data (C : Type) (H : C → C → Prop) where
 a : C
 b : C
 f : C
 m : C
 beta : C
 last : C
 left : List C
 right : List C
 conn : List C
 ban : ¬H a b
 A : Run H a (f::left) a
 M : Run H a (m::conn) last
 B : Run H last (b::right) beta
 D : Run H beta (b::right) beta
 exitM : H last b
 exitD : H beta b

variable (g : Data C H) (E : V → V → Prop) (u v : V)
inductive W : V → V → List C → Prop where
 | left : E i j → W i j (g.f::g.left)
 | right : E i j → W i j (g.b::g.right)
 | bridge : W u v (g.m::g.conn)
abbrev Good (z : V) := Core H (W g E u v) z g.b
variable {g E u v} {vs : List V}

theorem cross (t : Good g E u v z g.a x vs) : u ∈ vs := by
  induction vs generalizing x with
  | nil => cases t
  | cons _ _ ih =>
    cases t with
    | endp e => exact (g.ban e).elim
    | step w p _ t =>
      cases w with
      | bridge => simp
      | right _ => cases p with | add bad _ => exact (g.ban bad).elim
      | left _ =>
        rw [final_same p g.A] at t
        exact List.mem_cons_of_mem _ (ih t)

theorem second (t : Good g E u v z h x vs) (n : u ∉ vs) : Route E x vs z := by
  induction vs generalizing h x with
  | nil => cases t
  | cons _ _ ih =>
    cases t with
    | endp _ => exact .stop
    | step w p _ t =>
      simp at n
      cases w with
      | bridge => exact (n.1 rfl).elim
      | right e => exact .step e (ih t n.2)
      | left _ =>
        rw [final_same p g.A] at t
        exact (n.2 (cross t)).elim

theorem cut (t : Good g E u v z g.a x vs) :
    ∃ p q, Route E x p u ∧ Route E v q z ∧ vs = p++q := by
  induction vs generalizing x with
  | nil => cases t
  | cons _ _ ih =>
    cases t with
    | endp e => exact (g.ban e).elim
    | step w p n t =>
      cases w with
      | bridge => exact ⟨_,_,.stop,second t n,rfl⟩
      | right _ => cases p with | add bad _ => exact (g.ban bad).elim
      | left e =>
        rw [final_same p g.A] at t
        obtain ⟨_,_,a,b,rfl⟩ := ih t
        exact ⟨_,_,.step e a,b,rfl⟩

theorem nodup (t : Good g E u v z h x vs) : vs.Nodup := by
  induction t with
  | endp => simp
  | step _ _ n _ ih => exact List.nodup_cons.mpr ⟨n,ih⟩

theorem build2 (t : Route E x vs z) (n : vs.Nodup)
    (b : h = g.last ∨ h = g.beta) : Good g E u v z h x vs := by
  induction t generalizing h with
  | stop => rcases b with rfl|rfl; exact .endp g.exitM; exact .endp g.exitD
  | step e _ ih =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp n
    exact .step (.right e) (by rcases b with rfl|rfl; exact g.B; exact g.D) a
      (ih d (Or.inr rfl))

theorem build1 {p q} (r : Route E x p u) (t : Route E v q z) (n : (p++q).Nodup) :
    Good g E u v z g.a x (p++q) := by
  induction r with
  | stop =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp n
    exact .step .bridge g.M a (build2 t d (.inl rfl))
  | step e _ ih =>
    obtain ⟨a,d⟩ := List.nodup_cons.mp n
    exact .step (.left e) g.A a (ih d)

theorem coloured_linkage (g : Data C H) :
    (∃ ls, Raw H (W g E u v) z g.b g.a (base x) ls) ↔
    ∃ p q, Route E x p u ∧ Route E v q z ∧ (p++q).Nodup := by
  constructor
  · rintro ⟨_,w⟩
    obtain ⟨_,t,_⟩ := compress w
    obtain ⟨_,_,r,s,e⟩ := cut t
    exact ⟨_,_,r,s,e ▸ nodup t⟩
  · rintro ⟨_,_,r,t,n⟩
    obtain ⟨_,q,_⟩ := expand (build1 (g:=g) r t n)
    exact ⟨_,q⟩
#print axioms coloured_linkage
end Chains
