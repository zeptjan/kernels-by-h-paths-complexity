import Std
namespace Logic
variable {V I : Type}

/-- Equal cardinality forces a guessed subtable to be exact. -/
theorem exact_table (all : List V) (cover : ∀ x, x ∈ all)
    (t g : V → Bool) (sub : ∀ x, g x = true → t x = true)
    (large : (all.filter t).length ≤ (all.filter g).length) : g = t := by
  have le (l : List V) : (l.filter g).length ≤ (l.filter t).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      cases h : g a
      · cases f : t a <;> simp [h,f] <;> omega
      · simp [h,sub a h,ih]
  funext x
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp (cover x)
  cases h : g x
  · cases f : t x
    · rfl
    · have a := le p
      have b := le q
      simp [List.filter_append,h,f] at large
      omega
  · exact (sub x h).symm

theorem parallel_query (all : List V) (cover : ∀ x, x ∈ all)
    (t : V → Bool) (want : (V → Bool) → Prop) :
    want t ↔ ∃ g : V → Bool, (∀ x, g x = true → t x = true) ∧
      (all.filter t).length ≤ (all.filter g).length ∧ want g := by
  constructor
  · exact fun h => ⟨t,fun _ h => h,Nat.le_refl _,h⟩
  · rintro ⟨g,sub,n,y⟩
    rw [exact_table all cover t g sub n] at y
    exact y

def Kernel (R : V → V → Prop) (K : V → Prop) :=
  (∀ x y, K x → K y → ¬ R x y) ∧ ∀ x, ¬ K x → ∃ y, R x y ∧ K y

theorem kernel_nor (R : V → V → Prop) (K : V → Prop) :
    Kernel R K ↔ ∀ x, K x ↔ ¬ ∃ y, R x y ∧ K y := by
  constructor
  · rintro ⟨h,a⟩ x
    exact ⟨fun k ⟨y,r,l⟩ => h x y k l r,fun f => Classical.byContradiction (fun n => f (a x n))⟩
  · intro f
    constructor
    · exact fun x y k l r => (f x).mp k ⟨y,r,l⟩
    · exact fun x n => Classical.byContradiction (fun h => n ((f x).mpr h))

structure Interface (R : V → V → Prop) (s : V) (p : I → V)
    (J : I → I → Prop) (q : I → Prop) : Prop where
  sink : ∀ v, ¬ R s v
  distinct : ∀ i, p i ≠ s
  guard : ∀ v, v ≠ s → (∀ i, v ≠ p i) → R v s
  wires : ∀ i j, R (p i) (p j) ↔ J i j
  inputs : ∀ i, R (p i) s ↔ q i

def Solves (J : I → I → Prop) (q k : I → Prop) :=
  ∀ i, k i ↔ ¬ q i ∧ ¬ ∃ j, J i j ∧ k j

theorem lift_iff {R : V → V → Prop} {s : V} {p : I → V}
    {J : I → I → Prop} {q : I → Prop} (h : Interface R s p J q) :
    (∃ K, Kernel R K) ↔ ∃ k, Solves J q k := by
  constructor
  · rintro ⟨K,w⟩
    have f := (kernel_nor R K).mp w
    have S : K s := (f s).mpr (fun ⟨v,t,_⟩ => h.sink v t)
    refine ⟨fun i => K (p i), fun i => ?_⟩
    constructor
    · intro y
      exact ⟨fun u => w.1 _ _ y S ((h.inputs i).mpr u),
        fun ⟨j,r,l⟩ => w.1 _ _ y l ((h.wires i j).mpr r)⟩
    · rintro ⟨a,b⟩
      apply (f _).mpr
      rintro ⟨v,r,t⟩
      by_cases eq : v = s
      · subst v; exact a ((h.inputs i).mp r)
      exact w.1 v s t S (h.guard v eq (by
        rintro j rfl
        exact b ⟨j,(h.wires i j).mp r,t⟩))
  · rintro ⟨k,f⟩
    let K (v : V) := v = s ∨ ∃ i, v = p i ∧ k i
    refine ⟨K,?_,?_⟩
    · rintro v u (rfl|⟨i,rfl,y⟩) l
      · exact h.sink u
      · rcases l with rfl | ⟨j,rfl,z⟩
        · exact fun r => ((f i).mp y).1 ((h.inputs i).mp r)
        · exact fun r => ((f i).mp y).2 ⟨j,(h.wires i j).mp r,z⟩
    · intro v n
      by_cases m : ∃ i, v = p i
      · obtain ⟨i,rfl⟩ := m
        apply Classical.byContradiction
        intro no
        apply n
        exact .inr ⟨i,rfl,(f i).mpr ⟨fun a => no ⟨s,(h.inputs i).mpr a,.inl rfl⟩,
          fun ⟨j,d,t⟩ => no ⟨p j,(h.wires i j).mpr d,.inr ⟨j,rfl,t⟩⟩⟩⟩
      · exact ⟨s,h.guard v (fun e => n (.inl e)) (fun i e => m ⟨i,e⟩),.inl rfl⟩

theorem triangle (o : Prop) :
    (∃ a b c : Prop, (a ↔ ¬ b ∧ ¬ o) ∧ (b ↔ ¬ c) ∧ (c ↔ ¬ a)) ↔ o := by
  constructor
  · rintro ⟨a,b,c,h,i,j⟩
    grind
  · intro h
    exact ⟨False,False,True,by simp [h]⟩

theorem triangle_exact (o a b c : Prop) :
    ((a ↔ ¬ b ∧ ¬ o) ∧ (b ↔ ¬ c) ∧ (c ↔ ¬ a)) ↔
      o ∧ ¬ a ∧ ¬ b ∧ c := by grind

theorem nor_unique {J : I → I → Prop} {q k l : I → Prop} (rank : I → Nat)
    (less : ∀ i j, J i j → rank j < rank i) (a : Solves J q k) (b : Solves J q l) :
    k = l := by
  funext i
  apply propext
  generalize h : rank i = n
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    have f : (∃ j, J i j ∧ k j) ↔ ∃ j, J i j ∧ l j := by
      constructor
      · rintro ⟨j,e,m⟩
        exact ⟨j,e,(ih _ (h ▸ less i j e) j rfl).mp m⟩
      · rintro ⟨j,e,m⟩
        exact ⟨j,e,(ih _ (h ▸ less i j e) j rfl).mpr m⟩
    exact (a i).trans ((and_congr_right (fun _ => not_congr f)).trans (b i).symm)

theorem nor_exists {J : I → I → Prop} (q : I → Prop) (rank : I → Nat)
    (less : ∀ i j, J i j → rank j < rank i) : ∃ k, Solves J q k := by
  let step : Nat → I → Prop := fun n =>
    Nat.rec (motive := fun _ => I → Prop) (fun _ => False)
      (fun _ prev i => ¬ q i ∧ ¬ ∃ j, J i j ∧ prev j) n
  have eq (n : Nat) (i : I) (h : rank i < n) :
      step n i ↔ step (rank i+1) i := by
    induction n using Nat.strongRecOn generalizing i with
    | ind n ih =>
      cases n with
      | zero => omega
      | succ n =>
        change (¬ q i ∧ ¬ ∃ j, J i j ∧ step n j) ↔
              (¬ q i ∧ ¬ ∃ j, J i j ∧ step (rank i) j)
        apply and_congr_right
        intro _
        apply not_congr
        apply exists_congr
        intro j
        apply and_congr_right
        intro e
        have lt := less i j e
        exact (ih n (by omega) j (by omega)).trans ((ih (rank i) h j lt).symm)
  refine ⟨fun i => step (rank i + 1) i, fun i => ?_⟩
  change (¬ q i ∧ ¬ ∃ j, J i j ∧ step (rank i) j) ↔ _
  exact and_congr_right (fun _ => not_congr (exists_congr
    (fun j => and_congr_right (fun e => eq _ _ (less i j e)))))

theorem projected_unique {R : V → V → Prop} {s : V} {p : I → V}
    {J : I → I → Prop} {q : I → Prop} (h : Interface R s p J q)
    {K L : V → Prop} (a : Kernel R K) (b : Kernel R L)
    (same : ∀ i, K (p i) ↔ L (p i)) : K = L := by
  have force {T} (t : Kernel R T) : T s :=
    ((kernel_nor _ _).mp t s).mpr (fun ⟨v,r,_⟩ => h.sink v r)
  funext v
  apply propext
  by_cases e : v = s
  · subst v; exact iff_of_true (force a) (force b)
  by_cases f : ∃ i, v = p i
  · obtain ⟨i,rfl⟩ := f; exact same i
  have r := h.guard v e (fun i g => f ⟨i,g⟩)
  exact iff_of_false (fun k => a.1 v s k (force a) r) (fun l => b.1 v s l (force b) r)
end Logic
