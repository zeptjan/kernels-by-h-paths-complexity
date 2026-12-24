import Ports
namespace Extra
open Ports Ports.V
variable {I X C : Type} {g : Spec I X C}

/-- Restrict paths by requiring every logged vertex to be retained. -/
def On (g : Spec I X C) (keep : V I X → Prop) (u v : Subtype keep) :=
  u.val ≠ v.val ∧ ∃ vs, Path g none u.val vs v.val ∧ ∀ z ∈ vs, keep z

variable {keep : V I X → Prop}

theorem stays (closed : ∀ {x y a b}, E g x y a b → keep x → keep y)
    {u v h vs} (w : Path g h u vs v) (hu : keep u) : ∀ z ∈ vs, keep z := by
  induction w with
  | stop => simpa using hu
  | go e _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hu
    · exact ih (closed e hu) z h

theorem restrict_iff (closed : ∀ {x y a b}, E g x y a b → keep x → keep y)
    (u v : Subtype keep) : On g keep u v ↔ Reach g u.val v.val := by
  constructor
  · rintro ⟨a,l,b,_⟩
    exact ⟨a,l,b⟩
  · rintro ⟨a,l,b⟩
    exact ⟨a,l,b,stays closed b u.property⟩

theorem retained (closed : ∀ {x y a b}, E g x y a b → keep x → keep y)
    (ks : keep s) (kp : ∀ i, keep (p i)) :
    Logic.Interface (On g keep) ⟨s,ks⟩ (fun i => ⟨p i,kp i⟩) g.J (Query g) where
  sink _ r := (interface g).sink _ ((restrict_iff closed _ _).mp r)
  distinct i eq := (interface g).distinct i (congrArg Subtype.val eq)
  guard _ ne np := (restrict_iff closed _ _).mpr
    ((interface g).guard _ (fun e => ne (Subtype.ext e)) (fun i e => np i (Subtype.ext e)))
  wires i j := (restrict_iff closed _ _).trans ((interface g).wires i j)
  inputs i := (restrict_iff closed _ _).trans ((interface g).inputs i)

variable {V : Type} {R : V → V → Prop} {sink : V} {port : I → V}
  {J : I → I → Prop} {q : I → Prop}
def liftSet (sink : V) (port : I → V) (k : I → Prop) (v : V) :=
  v = sink ∨ ∃ i, v = port i ∧ k i

theorem exact_projection (h : Logic.Interface R sink port J q)
    (inj : ∀ {i j}, port i = port j → i = j) (k : I → Prop) :
    Logic.Solves J q k ↔ ∃ K, (Logic.Kernel R K ∧ ∀ i, K (port i) ↔ k i) ∧
      ∀ L, (Logic.Kernel R L ∧ ∀ i, L (port i) ↔ k i) → L = K := by
  have atPort : ∀ i, liftSet sink port k (port i) ↔ k i := by
    intro i
    constructor
    · rintro (e|⟨j,e,m⟩)
      · exact (h.distinct i e).elim
      · exact (inj e).symm ▸ m
    · exact fun m => .inr ⟨i,rfl,m⟩
  constructor
  · intro f
    have a : Logic.Kernel R (liftSet sink port k) := by
      constructor
      · rintro v u (rfl|⟨i,rfl,m⟩) b
        · exact h.sink u
        rcases b with rfl|⟨j,rfl,n⟩
        · exact fun r => ((f i).mp m).1 ((h.inputs i).mp r)
        · exact fun r => ((f i).mp m).2 ⟨j,(h.wires i j).mp r,n⟩
      · intro v n
        by_cases m : ∃ i, v = port i
        · obtain ⟨i,rfl⟩ := m
          apply Classical.byContradiction
          intro no
          apply n
          exact (atPort i).mpr ((f i).mpr
            ⟨fun b => no ⟨sink,(h.inputs i).mpr b,.inl rfl⟩,
             fun ⟨j,e,b⟩ => no ⟨port j,(h.wires i j).mpr e,(atPort j).mpr b⟩⟩)
        · exact ⟨sink,h.guard v (fun e => n (.inl e)) (fun i e => m ⟨i,e⟩),.inl rfl⟩
    exact ⟨_,⟨a,atPort⟩,fun L b => Logic.projected_unique h b.1 a
      (fun i => (b.2 i).trans (atPort i).symm)⟩
  · rintro ⟨K,⟨a,proj⟩,_⟩
    have f := (Logic.kernel_nor R K).mp a
    have ks : K sink := (f sink).mpr (fun ⟨v,t,_⟩ => h.sink _ t)
    intro i
    rw [← proj i, f]
    constructor
    · intro n
      exact ⟨fun b => n ⟨sink,(h.inputs i).mpr b,ks⟩,
        fun ⟨j,e,b⟩ => n ⟨port j,(h.wires i j).mpr e,(proj j).mpr b⟩⟩
    · rintro ⟨u,b⟩ ⟨v,r,t⟩
      by_cases e : v = sink
      · subst v; exact u ((h.inputs i).mp r)
      exact a.1 v sink t ks (h.guard v e (by
        rintro j rfl
        exact b ⟨j,(h.wires i j).mp r,(proj j).mp t⟩))
#print axioms stays
#print axioms restrict_iff
#print axioms retained
#print axioms exact_projection
end Extra
