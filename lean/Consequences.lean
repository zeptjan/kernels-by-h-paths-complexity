import Logic
open Logic
namespace Consequences
variable {V : Type} {A B : V → V → Prop} {p s : V} {K : V → Prop}

-- A is the old closure. B has lost the pair (p,s).
theorem survives (flux : ∀ i j, A i j ↔ B i j ∨ (i = p ∧ j = s))
    (sink : ∀ v, ¬ A s v) (k : Kernel A K) :
    Kernel B K ↔ ∃ j, B p j ∧ K j := by
  have ks : K s := (kernel_nor _ _ |>.mp k s).mpr (by
    rintro ⟨j,e,_⟩
    exact sink j e)
  have np : ¬ K p := fun z => k.1 p s z ks ((flux p s).mpr (.inr ⟨rfl,rfl⟩))
  constructor
  · exact fun h => h.2 p np
  · intro hits
    refine ⟨fun i j hi hj e => k.1 i j hi hj ((flux i j).mpr (.inl e)), ?_⟩
    intro i hi
    obtain ⟨j,e,hj⟩ := k.2 i hi
    rcases (flux i j).mp e with u|⟨rfl,_⟩
    · exact ⟨j,u,hj⟩
    · exact hits

theorem transferBack (flux : ∀ i j, A i j ↔ B i j ∨ (i = p ∧ j = s))
    (k : Kernel B K) (np : ¬ K p) : Kernel A K := by
  constructor
  · intro i j hi hj e
    rcases (flux i j).mp e with u|⟨rfl,_⟩
    · exact k.1 i j hi hj u
    · exact np hi
  · intro i hi
    obtain ⟨j,e,hj⟩ := k.2 i hi
    exact ⟨j,(flux i j).mpr (.inl e),hj⟩

theorem another (flux : ∀ i j, A i j ↔ B i j ∨ (i = p ∧ j = s))
    (sink : ∀ v, ¬ A s v) (lost : ¬ B p s) (k : Kernel A K) (k' : Kernel B K) :
    ∃ j, K j ∧ j ≠ s := by
  obtain ⟨j,e,h⟩ := (survives flux sink k).mp k'
  exact ⟨j,h,fun eq => lost (eq ▸ e)⟩

-- Only the three output rows matter. Other targets can be arbitrary
-- auxiliary vertices, provided they reach the forced sink.
theorem filterKernels {v w o : V}
    (flux : ∀ i j, A i j ↔ B i j ∨ (i = p ∧ j = s))
    (sink : ∀ j, ¬ A s j)
    (pv : B p v) (po : B p o) (vw : B v w) (wp : B w p)
    (rowP : ∀ j, B p j → j = v ∨ j = o ∨ B j s)
    (rowV : ∀ j, B v j → j = w ∨ B j s)
    (rowW : ∀ j, B w j → j = p ∨ B j s) :
    Kernel B K ↔ Kernel A K ∧ K o := by
  constructor
  · intro kb
    have ks : K s := (kernel_nor _ _ |>.mp kb s).mpr (by
      rintro ⟨j,e,_⟩
      exact sink j ((flux s j).mpr (.inl e)))
    have aux : ∀ j, K j → ¬ B j s := fun j h => kb.1 j s h ks
    have np : ¬ K p := by
      intro hp
      have nv : ¬ K v := fun hv => kb.1 p v hp hv pv
      obtain ⟨j,e,hj⟩ := kb.2 v nv
      rcases rowV j e with rfl | a
      · exact kb.1 j p hj hp wp
      · exact aux j hj a
    have kw : K w := (kernel_nor _ _ |>.mp kb w).mpr (by
      rintro ⟨j,e,hj⟩
      rcases rowW j e with eq|a
      · exact np (eq ▸ hj)
      · exact aux j hj a)
    refine ⟨transferBack flux kb np,?_⟩
    obtain ⟨j,e,hj⟩ := kb.2 p np
    rcases rowP j e with eq|eq|a
    · exact (kb.1 v w (eq ▸ hj) kw vw).elim
    · exact eq ▸ hj
    · exact (aux j hj a).elim
  · rintro ⟨ka,ho⟩
    exact (survives flux sink ka).mpr ⟨o,po,ho⟩

variable {n : Nat}
-- m is the maximum attainable score, test i is the condition i < m.
def System (m : Fin n) (accept : Fin n → Prop) (active u z : Prop) (t : Fin n → Prop) :=
  (u ↔ ¬ (active ∨ z ∨ ∃ i, accept i ∧ t i)) ∧
  (z ↔ ¬ ∃ i, t i) ∧
  ∀ i, t i ↔ ¬ (i < m ∨ u ∨ ∃ j, j < i ∧ t j)

theorem exact (m : Fin n) (accept : Fin n → Prop) (active u z : Prop) (t : Fin n → Prop) :
    System m accept active u z t ↔
    (active ∨ accept m) ∧ ¬ u ∧ ¬ z ∧ (∀ i, t i ↔ i = m) := by
  constructor
  · rintro ⟨hu,hz,ht⟩
    have nu : ¬ u := by
      intro v
      apply hu.mp v
      right
      left
      apply hz.mpr
      rintro ⟨i,h⟩
      exact ht i |>.mp h <| .inr (.inl v)
    have lo : ∀ i, i < m → ¬ t i := fun i h a => (ht i).mp a (.inl h)
    have mid : t m := by
      apply (ht m).mpr
      rintro (h|h|⟨j,l,w⟩)
      · omega
      · exact nu h
      · exact lo j l w
    have nz : ¬ z := fun v => hz.mp v ⟨m,mid⟩
    have point : ∀ i, t i ↔ i = m := by
      intro i
      constructor
      · intro h
        have a : ¬ i < m := fun e => lo i e h
        have b : ¬ m < i := fun e => (ht i).mp h (.inr (.inr ⟨m,e,mid⟩))
        omega
      · rintro rfl
        exact mid
    refine ⟨?_,nu,nz,point⟩
    by_cases e : active
    · exact .inl e
    right
    apply Classical.byContradiction
    intro na
    apply nu
    apply hu.mpr
    rintro (h|h|⟨i,w,v⟩)
    · exact e h
    · exact nz h
    · exact na ((point i).mp v ▸ w)
  · rintro ⟨yes,nu,nz,point⟩
    refine ⟨⟨fun h => (nu h).elim,?_⟩,⟨fun h => (nz h).elim,?_⟩,?_⟩
    · intro h
      rcases yes with a|a
      · exact (h (.inl a)).elim
      · exact (h (.inr (.inr ⟨m,a,(point m).mpr rfl⟩))).elim
    · intro h
      exact (h ⟨m,(point m).mpr rfl⟩).elim
    · intro i
      rw [point i]
      constructor
      · rintro rfl (h|h|⟨j,l,w⟩)
        · omega
        · exact nu h
        · have := (point j).mp w
          omega
      · intro h
        have a : ¬ i < m := fun e => h (.inl e)
        have b : ¬ m < i := fun e => h (.inr (.inr ⟨m,e,(point m).mpr rfl⟩))
        omega
end Consequences
#print axioms Consequences.survives
#print axioms Consequences.transferBack
#print axioms Consequences.another
#print axioms Consequences.filterKernels
#print axioms Consequences.exact
