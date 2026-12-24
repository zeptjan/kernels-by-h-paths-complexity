import Ports
import Bundles
namespace Stronger
open Paths
variable {V C : Type} {D : V → V → Prop}
-- Each edge-label square is in state YW (true) or XZ (false).
-- These are the three constraints remaining after one port per block is fixed.
def Extension (D : V → V → Prop) (f : V → C) (w : V → V → C → Prop) :=
  (∀ i j, D i j → w i j (f i)) ∧
  (∀ i j, D i j → ¬w i j (f j)) ∧
  ∀ i j k c, D i j → D j k → w i j c → w j k c

theorem propagation {f : V → C} {w} (ext : Extension D f w)
    {x y} (t : TC D x y) : ∀ a, (a = f x ∨ ∃ z, D z x ∧ w z x a) → a ≠ f y := by
  induction t with
  | edge e =>
    rintro a h rfl
    apply ext.2.1 _ _ e
    rcases h with h|⟨_,k,b⟩
    · rw [h]; exact ext.1 _ _ e
    exact ext.2.2 _ _ _ _ k e b
  | cons e _ ih =>
    intro a h
    apply ih
    refine .inr ⟨_,e,?_⟩
    rcases h with rfl|⟨_,k,b⟩
    · exact ext.1 _ _ e
    exact ext.2.2 _ _ _ _ k e b

theorem extends_iff (D : V → V → Prop) (f : V → C) :
    (∃ w, Extension D f w) ↔ ∀ i j, TC D i j → f i ≠ f j := by
  constructor
  · rintro ⟨_,h⟩ i j t
    exact propagation h t _ (.inl rfl)
  · intro h
    refine ⟨fun i _ a => ∃ z, (z = i ∨ TC D z i) ∧ f z = a,?_,?_,?_⟩
    · exact fun i _ _ => ⟨i,.inl rfl,rfl⟩
    · rintro i j e ⟨z,r,k⟩
      apply h z j _ k
      rcases r with rfl|t
      · exact .edge e
      exact t.trans (.edge e)
    · rintro i j k a e _ ⟨z,r,s⟩
      refine ⟨z,.inr ?_,s⟩
      rcases r with rfl|t
      · exact .edge e
      exact t.trans (.edge e)

open Bundles
def Thin (A : C → Prop) := ∃ x y, A = pair x y
def Small (H : C → C → Prop) (A B : C → Prop) := Thin A ∧ Thin B ∧ Bundles.D H A B
variable {H : C → C → Prop} {A B : C → Prop}

theorem tiny_bridge (ta : Thin A) (tb : Thin B) (a : live H A) (b : live H B) :
    TC (Small H) A B := by
  obtain ⟨x,y,m,h⟩ := a.2
  obtain ⟨u,v,n,k⟩ := b.1
  exact .cons (b:=pair y v) ⟨ta,⟨_,_,rfl⟩,x,y,m,.inl rfl,h⟩
    (.edge ⟨⟨_,_,rfl⟩,tb,v,u,.inr rfl,n,k⟩)

theorem forget_small (p : TC (Small H) A B) : Thin A ∧ Thin B ∧ TC (Bundles.D H) A B := by
  induction p with
  | edge e => exact ⟨e.1,e.2.1,.edge e.2.2⟩
  | cons e _ ih => exact ⟨e.1,ih.2.1,.cons e.2.2 ih.2.2⟩

theorem width_two (H : C → C → Prop) : Safe (Small H) ↔ Safe (Bundles.D H) := by
  constructor
  · intro s
    apply pair_test.mpr
    intro a b c d l r
    have t : Thin (pair a b) := ⟨_,_,rfl⟩
    have u : Thin (pair c d) := ⟨_,_,rfl⟩
    exact (s (tiny_bridge t t l l) (tiny_bridge u u r r) (tiny_bridge t u l r)).2.2
  · intro s A B a b r
    exact ⟨(forget_small r).1,(forget_small r).2.1,
      s (forget_small a).2.2 (forget_small b).2.2 (forget_small r).2.2⟩

open Ports
theorem no_queries_triangle (g : Spec (Fin 3) X C)
    (off : ∀ i x f, ¬g.enter i x f) (cycle : ∀ i j, g.J i j ↔ j = i+1) :
    ¬ ∃ K, Logic.Kernel (Reach g) K := by
  intro h
  obtain ⟨k,r⟩ := (existence g).mp h
  have no (i) : ¬Query g i := by
    rintro ⟨x,f,_,a,_⟩
    exact off i x f a
  have rule (i) : k i ↔ ¬ k (i+1) := by simpa [no,cycle] using r i
  have a : k 0 ↔ ¬k 1 := rule 0
  have b : k 1 ↔ ¬k 2 := rule 1
  have c : k 2 ↔ ¬k 0 := rule 2
  grind
#print axioms extends_iff
#print axioms width_two
#print axioms no_queries_triangle

-- Colours 0=a, 1=the middle letter, 2=b. All turns except 02.
abbrev Fone (a b : Fin 3) := ¬ (a = 0 ∧ b = 2)
def thirteen : Spec (Fin 3) Empty (Fin 3) where
  H := Fone
  J i j := j = i+1
  irr := by decide
  mode := Mode.R
  a := 0
  b := 2
  beta := 2
  first := 1
  last := 1
  block := by decide
  ret := by decide
  l := by decide
  st := by decide
  ss := by decide
  rr := by decide
  enter _ _ _ := False
  inner _ _ _ _ := False
  finish _ _ _ := False
theorem Fone_counterexample : ¬ ∃ K, Logic.Kernel (Reach thirteen) K :=
  no_queries_triangle thirteen (by intro _ x; cases x) (by intros; rfl)
#print axioms Fone_counterexample
end Stronger
