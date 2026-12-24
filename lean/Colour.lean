import Logic
namespace Colour
open Logic
/-- The length-three constraint for ordered colours (i,j), with h the third. -/
def Extend (u v i j h : Fin 3) :=
  ∃ x y : Fin 3, (x=i ∨ x=h) ∧ (y=h ∨ y=j) ∧ u ≠ x ∧ x ≠ y ∧ y ≠ v

theorem pair_filter : ∀ u v i j h : Fin 3, i ≠ j → i ≠ h → j ≠ h →
    (Extend u v i j h ↔ ¬ (u=i ∧ v=j)) := by
  unfold Extend
  set_option maxRecDepth 10000 in
    set_option maxHeartbeats 3000000 in decide

abbrev I := Fin 4
abbrev T := Fin 3
def succ (i : T) : T := i+1
def next (e : T) : I := ⟨e.val+1,by omega⟩
def src (e : T) : I := ⟨e.val,by omega⟩

inductive V where
  | p : I → T → V
  | f : I → T → V
  | x : T → T → V
  | y : T → T → V
  | z : T → T → V
  | w : T → T → V
open V
inductive Col where | red | green | blue deriving DecidableEq
open Col
def tint : T → Col := fun a => if a = 0 then red else if a = 1 then green else blue

/-- Exactly the 60-vertex preprint instance. F is a rainbow triangle. -/
inductive E : V → V → Col → Prop where
  | cycle : E (p i a) (p i (succ a)) green
  | triangle : E (f i a) (f i (succ a)) (tint a)
  | exit : E (f i a) (p i b) green
  | xy : E (x e a) (y e a) green
  | yz : E (y e a) (z e a) blue
  | zw : E (z e a) (w e a) green
  | wx : E (w e a) (x e a) blue
  | into : E (p (src e) a) (x e a) blue
  | out : E (w e a) (p (next e) a) blue

inductive Mono : V → V → Col → Prop where
  | one : E u v c → Mono u v c
  | more : E u v c → Mono v t c → Mono u t c

def R (u v : V) := u ≠ v ∧ ∃ c, Mono u v c
variable {K : V → Prop}
theorem single {u v c} (e : E u v c) : R u v := by
  refine ⟨?_,c,.one e⟩
  have h : ∀ i, i ≠ succ i := by decide
  cases e <;> simp [h]

theorem green_end {i a v} (r : Mono (p i a) v green) : ∃ b, v = p i b := by
  suffices ∀ {u v c}, Mono u v c → ∀ j b, u = p j b → c = green → ∃ d, v = p j d by
    exact this r i a rfl rfl
  intro u v c t
  induction t with
  | one e =>
    intro j b eq h
    cases eq; cases h
    cases e
    exact ⟨_,rfl⟩
  | more e _ ih =>
    intro j b eq h
    cases eq; cases h
    cases e
    exact ih _ _ rfl rfl

theorem frow {i a v} (r : R (f i a) v) :
    v = f i (succ a) ∨ ∃ b, v = p i b := by
  obtain ⟨_,c,t⟩ := r
  cases t with
  | one e => cases e <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩
  | more e s =>
    cases e with
    | exit => exact .inr (green_end s)
    | triangle =>
      have ne : ∀ i, tint (succ i) ≠ tint i := by
        unfold tint
        decide
      have t : ∀ {b v d}, E (f i b) v d → d = tint b ∨ (d = green ∧ ∃ j, v = p i j) := by
        intro b v d h
        cases h <;> first | exact .inl rfl | exact .inr ⟨rfl,_,rfl⟩
      cases s with
      | one k =>
        rcases t k with l|h
        · exact (ne a l.symm).elim
        exact .inr h.2
      | more k rest =>
        rcases t k with l|⟨eq,b,rfl⟩
        · exact (ne a l.symm).elim
        rw [eq] at rest
        exact .inr (green_end rest)

theorem choice (k : Kernel R K) (i : I) : ∃ a, K (p i a) := by
  apply Classical.byContradiction
  intro n
  have eq (a : T) : K (f i a) ↔ ¬K (f i (succ a)) := by
    constructor
    · exact fun m z => k.1 _ _ m z (single .triangle)
    · intro g
      apply Classical.byContradiction
      intro no
      obtain ⟨v,r,t⟩ := k.2 _ no
      rcases frow r with rfl|⟨b,rfl⟩
      · exact g t
      · exact n ⟨b,t⟩
  have h : K (f i 0) ↔ ¬ K (f i 1) := eq 0
  have j : K (f i 1) ↔ ¬ K (f i 2) := eq 1
  have g : K (f i 2) ↔ ¬ K (f i 0) := eq 2
  grind

theorem forced (k : Kernel R K) (e a : T) (no : ¬ K (x e a)) : K (w e a) := by
  obtain ⟨v,⟨_,c,t⟩,m⟩ := k.2 _ no
  have yy : v = y e a := by
    cases t with
    | one f => cases f; rfl
    | more f s =>
      cases f
      cases s with
      | one g => cases g
      | more g => cases g
  subst v
  obtain ⟨v,⟨_,c,t⟩,r⟩ := k.2 _ (fun n => k.1 _ _ m n (single .yz))
  have ww : v = w e a := by
    cases t with
    | one f => cases f; rfl
    | more f s =>
      cases f
      cases s with
      | one g => cases g
      | more g => cases g
  exact ww ▸ r

theorem start (k : Kernel R K) (e a : T) (m : K (p (src e) a)) : K (w e a) :=
  forced k e a (fun n => k.1 _ _ m n (single .into))

theorem push (k : Kernel R K) (e d a : T) (h : next e = src d)
    (m : K (w e a)) : K (w d a) := by
  apply forced k
  intro n
  apply k.1 _ _ m n
  have r : E (p (next e) a) (x d a) blue := by rw [h]; exact .into
  exact ⟨by simp,blue,.more .out (.one r)⟩

theorem no_kernel : ¬ ∃ K, Kernel R K := by
  rintro ⟨K,k⟩
  obtain ⟨a,h⟩ := choice k 0
  obtain ⟨b,j⟩ := choice k 1
  obtain ⟨c,l⟩ := choice k 2
  obtain ⟨d,m⟩ := choice k 3
  have out' (e t : T) (u : K (w e t)) : ¬ K (p (next e) t) :=
    fun v => k.1 _ _ u v (single .out)
  have wa := start k 0 a h
  have waa := push k 0 1 a rfl wa
  have wb := start k 1 b j
  have ha : ¬ K (p 1 a) := out' 0 a wa
  have hb : ¬ K (p 2 a) := out' 1 a waa
  have hc : ¬ K (p 3 a) := out' 2 a (push k 1 2 a rfl waa)
  have hd : ¬ K (p 2 b) := out' 1 b wb
  have he : ¬ K (p 3 b) := out' 2 b (push k 1 2 b rfl wb)
  have hf : ¬ K (p 3 c) := out' 2 c (start k 2 c l)
  have bound : ∀ a b c d : T, a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by decide
  have := bound a b c d
  grind
end Colour
