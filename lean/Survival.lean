import Std

namespace Survival
variable {V C : Type} (E : V → V → C → Prop) (H : C → C → Prop)
-- Prefix ends at y, and permits departure on a fresh arc of colour d.
-- Its list logs all vertices, including both endpoints.
inductive Prefix (x : V) : V → C → List V → Prop where
  | start (d : C) : Prefix x x d [x]
  | step {y z c d vs} : Prefix x y c vs → E y z c → H c d →
      z ∉ vs → Prefix x z d (z :: vs)

def Can (x y : V) (d : C) := ∃ vs, Prefix E H x y d vs

theorem blocked {p : V} {a : C}
    (h : ∀ y c, E y p c → ¬ H c a) (x : V) :
    Can E H x p a ↔ x = p := by
  constructor
  · rintro ⟨vs,t⟩
    cases t with
    | start => rfl
    | step _ e ok _ => exact (h _ _ e ok).elim
  · rintro rfl
    exact ⟨_,.start _⟩

theorem shortcut {p c : V} {a : C}
    (incoming : ∀ y d, E y p d → y = c ∧ d = a) (x : V) :
    Can E H x p a → x = p ∨ Can E H x c a := by
  rintro ⟨vs,t⟩
  cases t with
  | start => exact Or.inl rfl
  | step prev e _ _ =>
    obtain ⟨rfl,rfl⟩ := incoming _ _ e
    exact Or.inr ⟨_,prev⟩

-- Last-step descriptions for a fresh relay r. O is old reachability
-- extended by false on all pairs involving r. The relay's sole exit is s.
def viaLS (O : V → V → Prop) (p r s : V) (a d : C) (x y : V) :=
  O x y ∨ (x = r ∧ y = s) ∨
    (Can E H x p a ∧ (y = r ∨ (y = s ∧ H a d)))

def viaR (O : V → V → Prop) (p c r s : V) (a b d : C) (x y : V) :=
  O x y ∨ (x = r ∧ y = s) ∨
    (Can E H x p d ∧ (y = r ∨ (y = s ∧ H d b))) ∨
    (Can E H x c a ∧ (y = r ∨ (y = s ∧ H a b)))

theorem changeLS {O : V → V → Prop} {p r s : V} {a b d : C}
    (h : ∀ y z, E y p z → ¬ H z a) (on : H a d) (off : ¬ H a b)
    (absent : ¬ O p s) (pr : p ≠ r) (sr : s ≠ r) (x y : V) :
    (viaLS E H O p r s a d x y ↔ viaLS E H O p r s a b x y ∨ (x=p ∧ y=s)) ∧
    ¬ viaLS E H O p r s a b p s := by
  unfold viaLS
  rw [blocked E H h x, blocked E H h p]
  grind

theorem changeR {O : V → V → Prop} {p c r s : V} {a b : C}
    (incoming : ∀ y d, E y p d → y = c ∧ d = a)
    (on : H b b) (off : ¬ H a b)
    (absent : ¬ O p s) (pr : p ≠ r) (sr : s ≠ r) (x y : V) :
    (viaR E H O p c r s a b b x y ↔ viaR E H O p c r s a b a x y ∨ (x=p ∧ y=s)) ∧
    ¬ viaR E H O p c r s a b a p s := by
  have h : ∀ y z, E y p z → ¬ H z b := by
    intro y z e
    rw [(incoming y z e).2]
    exact off
  have cut := shortcut E H incoming x
  have self : Can E H p p a := ⟨_,.start _⟩
  unfold viaR
  rw [blocked E H h x]
  grind

def triangle (active out u v w : Prop) :=
  (u ↔ ¬ active ∧ ¬ v ∧ ¬ out) ∧ (v ↔ ¬ w) ∧ (w ↔ ¬ u)

theorem before (out u v w : Prop) :
    triangle True out u v w ↔ (¬ u ∧ ¬ v ∧ w) := by
  unfold triangle
  grind

theorem after (out u v w : Prop) :
    triangle False out u v w ↔ (out ∧ triangle True out u v w) := by
  unfold triangle
  grind

end Survival

#print axioms Survival.blocked
#print axioms Survival.shortcut
#print axioms Survival.changeLS
#print axioms Survival.changeR
#print axioms Survival.before
#print axioms Survival.after
