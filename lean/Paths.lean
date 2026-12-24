import Std

namespace Paths
variable {V C : Type} {H : C → C → Prop}

/-- Positive transitive closure in the pattern, not in the host. -/
inductive TC (H : C → C → Prop) : C → C → Prop where
  | edge : H a b → TC H a b
  | cons : H a b → TC H b c → TC H a c

theorem TC.trans {a b c : C} (x : TC H a b) (y : TC H b c) : TC H a c := by
  induction x with
  | edge h => exact .cons h y
  | cons h _ ih => exact .cons h (ih y)

def Safe (H : C → C → Prop) :=
  ∀ ⦃a b⦄, TC H a a → TC H b b → TC H a b → H a b

theorem safe_iff_transitive (r : ∀ a, H a a) :
    Safe H ↔ ∀ ⦃a b c⦄, H a b → H b c → H a c := by
  constructor
  · exact fun s a b c x y => s (.edge (r a)) (.edge (r c)) (.cons x (.edge y))
  · intro t a b _ _ h
    induction h with
    | edge e => exact e
    | cons e _ ih => exact t e (ih (.edge (r _)) (.edge (r _)))

abbrev Host (V C : Type) := V → V → C → Prop
def OK (H : C → C → Prop) (p : Option C) (c : C) :=
  ∀ a, p = some a → H a c

/-- Log the source of each arc. Marked vertices cannot recur, and both
ends of every noncyclic arc must be marked. -/
inductive Walk (E : Host V C) (H : C → C → Prop) (S : V → Prop) :
    Option C → V → List V → V → Prop where
  | nil : Walk E H S p x [] x
  | step : E x y c → OK H p c → (TC H c c ∨ (S x ∧ S y)) →
      (S x → x ∉ xs ++ [z]) → Walk E H S (some c) y xs z →
      Walk E H S p x (x :: xs) z

variable {E : Host V C} {S : V → Prop} {p : Option C} {x y z : V}
    {a : C} {xs : List V}

/-- If the walk revisits x we can start at a later copy of x. -/
theorem skip (good : Safe H) (w : Walk E H S (some a) y xs z)
    (hit : x ∈ xs ++ [z]) (outside : ¬ S x)
    (prior : ∀ d, p = some d → TC H d d ∧ TC H d a) :
    ∃ ys, Walk E H S p x ys z ∧ ys.length ≤ xs.length ∧
      ∀ u, u ∈ ys → u ∈ xs := by
  induction xs generalizing a y with
  | nil =>
    cases w
    have h : x = z := by simpa using hit
    subst x
    exact ⟨[],.nil, Nat.le_refl _, fun u m => m⟩
  | cons v vs ih =>
    cases w with
    | @step _ b c _ _ _ e k cyc once tail =>
      have ac : H a c := k a rfl
      rcases List.mem_cons.mp hit with eq|later
      · subst x
        have cc : TC H c c := cyc.resolve_right (fun t => outside t.1)
        have ok : OK H p c := by
          intro d h
          exact good (prior d h).1 cc ((prior d h).2.trans (.edge ac))
        exact ⟨_,.step e ok cyc once tail, Nat.le_refl _, fun u m => m⟩
      · obtain ⟨l,r,n,m⟩ := ih tail later
          (fun d h => ⟨(prior d h).1,(prior d h).2.trans (.edge ac)⟩)
        exact ⟨l,r,by simp; omega,fun u h => List.mem_cons_of_mem _ (m u h)⟩

theorem erase (good : Safe H) (w : Walk E H S p x xs z)
    (past : ∀ d, p = some d → TC H d d ∨ S x) :
    ∃ ys, Walk E H S p x ys z ∧ (ys ++ [z]).Nodup ∧
      ∀ u, u ∈ ys → u ∈ xs := by
  generalize he : xs.length = n
  induction n using Nat.strongRecOn generalizing xs x p with
  | ind l ih =>
    cases w with
    | nil => exact ⟨[],.nil,by simp,fun u m => m⟩
    | @step v b c _ rest _ e k cyc once tail =>
      by_cases h : x ∈ rest ++ [z]
      · have out : ¬ S x := fun s => once s h
        obtain ⟨l,t,n,m⟩ := skip good tail h out (p:=p)
          (fun d eq => ⟨(past d eq).resolve_right out,.edge (k d eq)⟩)
        obtain ⟨r,s,d,f⟩ := ih l.length (by simp at he; omega) t past rfl
        exact ⟨r,s,d,fun u q => List.mem_cons_of_mem _ (m u (f u q))⟩
      · have prev : ∀ d, some c = some d → TC H d d ∨ S b := by
          rintro d eq
          cases eq
          exact cyc.imp_right And.right
        obtain ⟨r,s,d,f⟩ := ih rest.length (by simp at he; omega) tail prev rfl
        have no : x ∉ r ++ [z] := fun t => h (List.mem_append.mpr
          ((List.mem_append.mp t).imp_left (f x)))
        refine ⟨_,.step e k cyc (fun _ => no) s, List.nodup_cons.mpr ⟨no,d⟩,?_⟩
        intro u q
        exact List.mem_cons.mpr ((List.mem_cons.mp q).imp_right (f u))

theorem protected_to_simple (good : Safe H) (w : Walk E H S none x xs z) (ne : x ≠ z) :
    ∃ ys, Walk E H S none x ys z ∧ ys ≠ [] ∧ (ys ++ [z]).Nodup := by
  obtain ⟨l,t,d,_⟩ := erase good w (by simp)
  refine ⟨l,t,?_,d⟩
  rintro rfl
  cases t
  exact ne rfl

/-- A genuine path is a walk with every vertex protected. -/
theorem widen {T : V → Prop} (sub : ∀ v, S v → T v) (w : Walk E H S p x xs z)
    (simple : (xs ++ [z]).Nodup) : Walk E H T p x xs z := by
  induction w with
  | nil => exact .nil
  | step e k h _ _ ih =>
    have d := List.nodup_cons.mp simple
    exact .step e k (h.imp_right (fun f => ⟨sub _ f.1,sub _ f.2⟩)) (fun _ => d.1) (ih d.2)

theorem unique (w : Walk E H (fun _ => True) p x xs z) :
    (xs ++ [z]).Nodup := by
  induction w with
  | nil => simp
  | step _ _ _ h _ ih => exact List.nodup_cons.mpr ⟨h trivial,ih⟩

theorem mark (w : Walk E H (fun _ => True) p x xs z)
    (l : List C) (pool : ∀ b, (∀ a, p = some a → TC H a b) → ¬ TC H b b → b ∈ l) :
    ∃ m : List V, m.length ≤ 2*l.length ∧ Walk E H (· ∈ m) p x xs z := by
  induction w generalizing l with
  | nil => exact ⟨[],Nat.zero_le _,.nil⟩
  | @step x y c p xs z e k _ no tail ih =>
    have future (b : C) (f : ∀ d, some c = some d → TC H d b) (b0 : ¬ TC H b b) :
        b ∈ l := pool b (fun a r => .cons (k a r) (f c rfl)) b0
    by_cases h : TC H c c
    · obtain ⟨m,n,t⟩ := ih l future
      exact ⟨m,n,.step e k (.inl h) (fun _ => no trivial) t⟩
    · obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp
        (pool c (fun a r => .edge (k a r)) h)
      have rem (b : C) (f : ∀ d, some c = some d → TC H d b)
          (b0 : ¬ TC H b b) : b ∈ u ++ v := by
        have ne : b ≠ c := by rintro rfl; exact h (f _ rfl)
        have t := future b f b0
        simpa [ne] using t
      obtain ⟨m,n,t⟩ := ih (u++v) rem
      refine ⟨x::y::m,by simp at n ⊢; omega, .step e k (.inr ⟨by simp,by simp⟩)
        (fun _ => no trivial) (widen ?_ t (unique tail))⟩
      intro a ha
      simp [ha]

theorem protected_test (good : Safe H) (ne : x ≠ z) (l : List C) (all : ∀ c, c ∈ l) :
    (∃ xs, Walk E H (fun _ => True) none x xs z) ↔
    ∃ m : List V, m.length ≤ 2*l.length+2 ∧ x ∈ m ∧ z ∈ m ∧
       ∃ xs, Walk E H (· ∈ m) none x xs z := by
  constructor
  · rintro ⟨xs,t⟩
    obtain ⟨m,n,w⟩ := mark t l (fun c _ _ => all c)
    exact ⟨x::z::m,by simp; omega,by simp,by simp,xs,
      widen (fun v h => by simp [h]) w (unique t)⟩
  · rintro ⟨m,_,_,_,xs,t⟩
    obtain ⟨ys,w,_,d⟩ := protected_to_simple good t ne
    exact ⟨ys,widen (fun _ _ => trivial) w d⟩

end Paths
