import Std
namespace Counts

-- x and t are the remaining input and threshold. z records the low-bit comparison.
def update (x t : Nat) (z : Bool) : Bool :=
  if t % 2 = 0 then (!(decide (x % 2 = 1) || !z))
  else !(!(decide (x % 2 = 0) || z))

def run : Nat → Nat → Nat → Bool → Bool
  | 0, _, _, z => z
  | n+1, x, t, z => run n (x/2) (t/2) (update x t z)

theorem step (x t : Nat) (z : Bool) :
    (x/2 < t/2 ∨ (x/2 = t/2 ∧ update x t z = true)) ↔
    (x < t ∨ (x = t ∧ z = true)) := by
  unfold update
  cases z <;> split <;> simp <;> omega

theorem run_correct (n x t : Nat) (z : Bool) (hx : x < 2^n) (ht : t < 2^n) :
    run n x t z = true ↔ x < t ∨ (x = t ∧ z = true) := by
  induction n generalizing x t z with
  | zero =>
    simp at hx ht
    simp [run,hx,ht]
  | succ n ih =>
    rw [Nat.pow_succ] at hx ht
    rw [run, ih (x/2) (t/2) (update x t z) (by omega) (by omega), step]

def Tri (e o p v w : Bool) : Prop :=
  p = (!(e || v || o)) ∧ v = (!w) ∧ w = (!p)

theorem tri_exact (e o p v w : Bool) :
    Tri e o p v w ↔ (e || o) = true ∧ p = false ∧ v = false ∧ w = true := by
  unfold Tri
  cases e <;> cases o <;> cases p <;> cases v <;> cases w <;> decide

def accepts (n a b x : Nat) (e : Bool) : Bool :=
  run n x a false && (e || run n x b false)

theorem unique_triangles (n a b x : Nat) (e p v w q y z : Bool) :
    (Tri false (run n x a false) p v w ∧ Tri e (run n x b false) q y z) ↔
    (accepts n a b x e = true ∧ p = false ∧ v = false ∧ w = true ∧
       q = false ∧ y = false ∧ z = true) := by
  simp only [tri_exact, accepts, Bool.false_or, Bool.and_eq_true]
  simp only [and_assoc, and_left_comm, and_comm]

theorem take_lt (m t : Nat) (h : t ≤ m) :
    (List.range m).filter (fun x => decide (x < t)) = List.range t := by
  induction m with
  | zero =>
    have : t = 0 := by omega
    simp [this]
  | succ m ih =>
    by_cases eq : t = m+1
    · subst t
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (List.mem_range.mp hx)
    · have le : t ≤ m := by omega
      rw [List.range_succ, List.filter_append, ih le]
      simp [Nat.not_lt.mpr le]

theorem exact_labels (n a b : Nat) (e : Bool) (h : b ≤ a) (ha : a < 2^n) :
    (List.range (2^n)).filter (fun x => accepts n a b x e) =
    List.range (if e then a else b) := by
  have hb : b < 2^n := by omega
  have bound : (if e then a else b) ≤ 2^n := by split <;> omega
  refine Eq.trans ?_ (take_lt _ _ bound)
  apply List.filter_congr
  intro x hx
  have hX := List.mem_range.mp hx
  apply Bool.eq_iff_iff.mpr
  cases e <;> simp [accepts,run_correct n x a false hX ha,run_correct n x b false hX hb] <;> omega

theorem exact_count (n a b : Nat) (e : Bool) (h : b ≤ a) (ha : a < 2^n) :
    ((List.range (2^n)).filter (fun x => accepts n a b x e)).length =
    (if e then a else b) := by
  rw [exact_labels n a b e h ha, List.length_range]

#print axioms step
#print axioms run_correct
#print axioms tri_exact
#print axioms unique_triangles
#print axioms take_lt
#print axioms exact_labels
#print axioms exact_count
end Counts
