import Survival
open Survival
namespace Bridge
variable {V C : Type} {E : V → V → C → Prop} {H : C → C → Prop}
  {r s x y p c : V} {a b d f : C} {vs : List V} {T : V → C → Prop}

-- A legal simple prefix, then a last fresh step with no condition on its successor.
def Reach (A : V → V → C → Prop) (G : C → C → Prop) (i j : V) :=
  ∃ u k l, Prefix A G i u k l ∧ A u j k ∧ j ∉ l

def add (A : V → V → C → Prop) (I : V → C → Prop) (z t : V) (e : C)
    (i j : V) (k : C) := A i j k ∨ (I i k ∧ j = z) ∨ (i = z ∧ j = t ∧ k = e)

structure Base (A : V → V → C → Prop) (z t : V) : Prop where
  sep : t ≠ z
  freshIn : ∀ i k, ¬ A i z k
  freshOut : ∀ j k, ¬ A z j k
  sink : ∀ j k, ¬ A t j k

theorem liftPrefix (h : Prefix E H x y f vs) :
    Prefix (add E T r s d) H x y f vs := by
  induction h with
  | start => exact .start _
  | step _ e ok n ih => exact .step ih (.inl e) ok n

theorem restrictPrefix (B : Base E r s)
    (h : Prefix (add E T r s d) H x y f vs) (nr : y ≠ r) (ns : y ≠ s) :
    Prefix E H x y f vs ∧ r ∉ vs ∧ s ∉ vs := by
  induction h with
  | start => exact ⟨.start _, by simp [Ne.symm nr, Ne.symm ns]⟩
  | @step u v k l w prev e turn n ih =>
    rcases e with e|⟨_,eq⟩|⟨_,eq,_⟩
    · have ur : u ≠ r := fun eq => B.freshOut v k (eq ▸ e)
      have us : u ≠ s := fun eq => B.sink v k (eq ▸ e)
      obtain ⟨q,m,t⟩ := ih ur us
      exact ⟨.step q e turn n, by simp [Ne.symm nr, Ne.symm ns, m, t]⟩
    · exact (nr eq).elim
    · exact (ns eq).elim

theorem split (B : Base E r s) (okT : ∀ i k, T i k → i ≠ r ∧ i ≠ s) :
    Reach (add E T r s d) H x y ↔ Reach E H x y ∨ (x = r ∧ y = s) ∨
    ∃ i k, T i k ∧ Can E H x i k ∧ (y = r ∨ (y = s ∧ H k d)) := by
  constructor
  · rintro ⟨u,k,l,h,e,_n⟩
    rcases e with e|⟨j,eq⟩|⟨rfl,rfl,rfl⟩
    · have ur : u ≠ r := fun eq => B.freshOut y k (eq ▸ e)
      have us : u ≠ s := fun eq => B.sink y k (eq ▸ e)
      exact .inl ⟨u,k,l,(restrictPrefix B h ur us).1,e,_n⟩
    · obtain ⟨ur,us⟩ := okT _ _ j
      exact .inr (.inr ⟨u,k,j,⟨_,(restrictPrefix B h ur us).1⟩,.inl eq⟩)
    · cases h with
      | start => exact .inr (.inl ⟨rfl,rfl⟩)
      | step prev edge turn _ =>
        rcases edge with e|⟨j,_⟩|⟨_,eq,_⟩
        · exact (B.freshIn _ _ e).elim
        · obtain ⟨ur,us⟩ := okT _ _ j
          exact .inr (.inr ⟨_,_,j,⟨_,(restrictPrefix B prev ur us).1⟩,.inr ⟨rfl,turn⟩⟩)
        · exact (B.sep eq.symm).elim
  · rintro (⟨u,k,l,h,e,n⟩|⟨rfl,rfl⟩|⟨i,k,j,⟨l,h⟩,fin⟩)
    · exact ⟨u,k,l,liftPrefix h,.inl e,n⟩
    · exact ⟨_,_,_,.start _,.inr (.inr ⟨rfl,rfl,rfl⟩),by simp [B.sep]⟩
    · have g : Prefix (add E T r s d) H x i k l := liftPrefix h
      obtain ⟨ir,is'⟩ := okT _ _ j
      obtain ⟨_,nr,ns⟩ := restrictPrefix B g ir is'
      have arc : add E T r s d i r k := .inr (.inl ⟨j,rfl⟩)
      rcases fin with rfl|⟨rfl,t⟩
      · exact ⟨_,_,_,g,arc,nr⟩
      · exact ⟨_,_,_,.step g arc t nr,.inr (.inr ⟨rfl,rfl,rfl⟩),by simp [B.sep,ns]⟩

def LS (A : V → V → C → Prop) (u z t : V) (i e : C) :=
  add A (fun v k => v = u ∧ k = i) z t e

def R (A : V → V → C → Prop) (u w z t : V) (i j e : C) :=
  add A (fun v k => (v = u ∧ k = e) ∨ (v = w ∧ k = i)) z t j

theorem pin (P : V → C → Prop) :
    (∃ i k, (i = p ∧ k = a) ∧ P i k) ↔ P p a := by
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,h⟩
    exact h
  · exact fun h => ⟨_,_,⟨rfl,rfl⟩,h⟩

theorem literalLS (B : Base E r s) (pr : p ≠ r) (ps : p ≠ s) :
    Reach (LS E p r s a d) H x y ↔ viaLS E H (Reach E H) p r s a d x y := by
  unfold LS viaLS
  rw [split B (by simp [pr,ps])]
  simp only [pin]

theorem literalR (B : Base E r s) (pr : p ≠ r) (ps : p ≠ s) (cr : c ≠ r) (cs : c ≠ s) :
    Reach (R E p c r s a b d) H x y ↔ viaR E H (Reach E H) p c r s a b d x y := by
  unfold R viaR
  rw [split B (by grind)]
  simp only [or_and_right, exists_or, pin]

theorem editLS (B : Base E r s) (pr : p ≠ r) (ps : p ≠ s)
    (h : ∀ y z, E y p z → ¬ H z a) (on : H a d) (off : ¬ H a b)
    (absent : ¬ Reach E H p s) (i j : V) :
    (Reach (LS E p r s a d) H i j ↔ Reach (LS E p r s a b) H i j ∨ (i=p ∧ j=s)) ∧
    ¬ Reach (LS E p r s a b) H p s := by
  simp only [literalLS B pr ps]
  exact changeLS E H h on off absent pr B.sep i j

theorem editR (B : Base E r s) (pr : p ≠ r) (ps : p ≠ s) (cr : c ≠ r) (cs : c ≠ s)
    (h : ∀ y z, E y p z → y = c ∧ z = a) (on : H b b) (off : ¬ H a b)
    (absent : ¬ Reach E H p s) (i j : V) :
    (Reach (R E p c r s a b b) H i j ↔ Reach (R E p c r s a b a) H i j ∨ (i=p ∧ j=s)) ∧
    ¬ Reach (R E p c r s a b a) H p s := by
  simp only [literalR B pr ps cr cs]
  exact changeR E H h on off absent pr B.sep i j
end Bridge
#print axioms Bridge.liftPrefix
#print axioms Bridge.restrictPrefix
#print axioms Bridge.split
#print axioms Bridge.pin
#print axioms Bridge.literalLS
#print axioms Bridge.literalR
#print axioms Bridge.editLS
#print axioms Bridge.editR
