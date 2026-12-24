import Extra
import Bridge
namespace Exact
open Logic
set_option maxHeartbeats 1000000

def Bit (x i : Nat) := x.testBit i = true
def Low (x t i : Nat) := x % 2^i < t % 2^i

theorem next (x t i : Nat) :
    Low x t (i+1) ↔ if t.testBit i then ¬ Bit x i ∨ Low x t i
      else ¬ Bit x i ∧ Low x t i := by
  unfold Low Bit
  rw [Nat.pow_succ, Nat.mod_mul, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq,
      Nat.testBit_eq_decide_div_mod_eq]
  have pos : 0 < 2^i := by exact Nat.two_pow_pos i
  have h := Nat.mod_lt x pos
  have k := Nat.mod_lt t pos
  rcases Nat.mod_two_eq_zero_or_one (x / 2^i) with h1|h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (t / 2^i) with h2|h2 <;>
    simp [h1,h2] <;> omega

theorem encode (n : Nat) (f : Fin n → Prop) :
    ∃ x, x < 2^n ∧ ∀ i : Fin n, f i ↔ Bit x i.val := by
  classical
  induction n with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,h,e⟩ := ih (fun i => f i.succ)
    let z := if f 0 then 1 else 0
    have hz : z < 2 := by unfold z; split <;> decide
    refine ⟨2*x+z, by rw [Nat.pow_succ]; omega, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Bit,Fin.val_zero,← Nat.mod_two_eq_one_iff_testBit_zero]
      unfold z
      split <;> simp_all <;> omega
    | succ j =>
      have eq : (2*x+z)/2 = x := by omega
      simpa only [Bit,Fin.val_succ,Nat.testBit_succ,eq] using e j

theorem recover {x y n : Nat} (a : x < 2^n) (b : y < 2^n)
    (eq : ∀ i : Fin n, Bit x i.val ↔ Bit y i.val) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n
  · exact Bool.eq_iff_iff.mpr (eq ⟨i,h⟩)
  have le : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b le)]

inductive P (n : Nat) where
 | x (i : Fin n) | y (i : Fin n)
 | one (d : Bool) | z (d : Bool) (i : Fin (n+1)) | mid (d : Bool) (i : Fin n)
 | u (d : Bool) | v (d : Bool) | w (d : Bool)
open P
variable {n : Nat}
abbrev T := Bool → Nat
def row (t : T) : P n → List (P n)
 | x i => [y i]
 | y i => [x i]
 | one _ => []
 | z d ⟨0,_⟩ => [one d]
 | z d ⟨j+1,h⟩ => if (t d).testBit j then [mid d ⟨j,by omega⟩]
      else [x ⟨j,by omega⟩,mid d ⟨j,by omega⟩]
 | mid d i => if (t d).testBit i.val then [y i,z d i.castSucc] else [z d i.castSucc]
 | u d => [v d,z d (Fin.last n)]
 | v d => [w d]
 | w d => [u d]

def J (t : T) (a b : P n) := b ∈ row t a
def Q (e : Bool) (a : P n) := a = u true ∧ e = true

theorem simple (t : T) (a : P n) : ¬ J t a a := by
  cases a with
  | z d i => rcases i with ⟨_|i,h⟩ <;> simp [J,row] <;> split <;> simp
  | mid d i => simp [J,row]; split <;> simp
  | _ => simp [J,row]

def val (t : T) (l : Nat) : P n → Prop
 | x i => Bit l i.val
 | y i => ¬ Bit l i.val
 | one _ => True
 | z d i => Low l (t d) i.val
 | mid d i => if (t d).testBit i.val then Bit l i.val ∧ ¬ Low l (t d) i.val
              else ¬ Low l (t d) i.val
 | u _ | v _ => False
 | w _ => True

theorem canonical (t : T) (e : Bool) (l : Nat)
    (ok : ∀ d, (d = true ∧ e = true) ∨ Low l (t d) n) :
    Solves (J t) (Q e) (val (n:=n) t l) := by
  intro i
  cases i with
  | z d i =>
    rcases i with ⟨_|j,h⟩
    · simp [val,Low,Q,J,row]; omega
    · have g := next l (t d) j
      cases ht : (t d).testBit j <;> simp [val,Q,J,row,ht] at g ⊢ <;> grind
  | mid d i =>
    cases ht : (t d).testBit i.val <;> simp [val,Q,J,row,ht]
  | u d => specialize ok d; simp [val,Q,J,row]; grind
  | _ => simp [val,Q,J,row]

theorem decode {t : T} {e : Bool} {k : P n → Prop}
    (sol : Solves (J t) (Q e) k) :
    ∃ l, l < 2^n ∧ (∀ d, (d = true ∧ e = true) ∨ Low l (t d) n) ∧ k = val t l := by
  obtain ⟨l,hx,bx⟩ := encode n (fun i => k (x i))
  have by' (i : Fin n) : k (y i) ↔ ¬ Bit l i.val := by
    simpa [Q,J,row,bx] using sol (y i)
  have mz (d : Bool) (i : Fin n) (h : k (z d i.castSucc) ↔ Low l (t d) i.val) :
      k (mid d i) ↔ val t l (mid d i) := by
    cases ht : (t d).testBit i.val <;>
      simpa [val,Q,J,row,ht,by',h] using sol (mid d i)
  have zs (d : Bool) (i : Fin (n+1)) : k (z d i) ↔ Low l (t d) i.val := by
    rcases i with ⟨j,h⟩
    induction j with
    | zero =>
      have r := sol (z d ⟨0,h⟩)
      have a := sol (one d)
      simp [J,row,Q,Low] at r a ⊢
      simp [r,a,Nat.mod_one]
    | succ j ih =>
      have m := mz d ⟨j,by omega⟩ (ih (by omega))
      have g := next l (t d) j
      have r := sol (z d ⟨j+1,h⟩)
      cases ht : (t d).testBit j <;>
        simp [val,Q,J,row,ht,bx] at r m g ⊢ <;> grind
  have tr (d : Bool) : ((d = true ∧ e = true) ∨ Low l (t d) n) ∧
      ¬ k (u d) ∧ ¬ k (v d) ∧ k (w d) := by
    have a := sol (u d)
    have b := sol (v d)
    have c := sol (w d)
    simp [Q,J,row,zs] at a b c
    grind
  refine ⟨l,hx,fun d => (tr d).1,?_⟩
  funext i
  apply propext
  cases i with
  | x i => exact bx i
  | y i => exact by' i
  | one d => simpa [val,Q,J,row] using sol (one d)
  | z d i => exact zs d i
  | mid d i => exact mz d i (zs d _)
  | u d => simp [val,(tr d).2.1]
  | v d => simp [val,(tr d).2.2.1]
  | w d => simp [val,(tr d).2.2.2]

def pair (a b : Nat) : T := fun d => if d then b else a

theorem accept {a b l : Nat} (e : Bool) (ba : b ≤ a) (ha : a < 2^n) (hl : l < 2^n) :
    (∀ d, (d = true ∧ e = true) ∨ Low l (pair a b d) n) ↔ l < (if e then a else b) := by
  have hb : b < 2^n := by omega
  cases e <;> simp [Bool.forall_bool,Low,pair,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt hb] <;> omega

variable {V : Type} {R : V → V → Prop} {s : V} {port : P n → V}
def select (s : V) (port : P n → V) (t : T) (l : Nat) :=
  Extra.liftSet s port (val t l)

theorem atPort (t : T) (inj : ∀ {i j}, port i = port j → i = j)
    (ne : ∀ i, port i ≠ s) (l : Nat) (i : P n) :
    select s port t l (port i) ↔ val t l i := by
  constructor
  · rintro (eq|⟨j,eq,h⟩)
    · exact (ne i eq).elim
    · exact (inj eq).symm ▸ h
  · exact fun h => .inr ⟨_,rfl,h⟩

def listing (s : V) (port : P n → V) (a b : Nat) (e : Bool) :=
  (List.range (if e then a else b)).map (select s port (pair a b))

theorem count {a b : Nat} {e : Bool} (ba : b ≤ a) (ha : a < 2^n)
    (I : Interface R s port (J (pair a b)) (Q e))
    (inj : ∀ {i j}, port i = port j → i = j) :
    (listing s port a b e).Nodup ∧
    (listing s port a b e).length = (if e then a else b) ∧
    ∀ K, Kernel R K ↔ K ∈ listing s port a b e := by
  have bound : (if e then a else b) < 2^n := by split <;> omega
  have read := atPort (pair a b) inj I.distinct
  refine ⟨?_,by simp [listing],?_⟩
  · unfold listing
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro l m ll mm lt eq
    have diff := recover (Nat.lt_trans (List.mem_range.mp ll) bound)
        (Nat.lt_trans (List.mem_range.mp mm) bound) (fun i => by
          have h := read l (x i)
          rw [eq] at h
          exact h.symm.trans (read m (x i)))
    exact (Nat.ne_of_lt lt) diff
  · intro K
    simp only [listing,List.mem_map,List.mem_range]
    constructor
    · intro h
      have sol : Solves (J (pair a b)) (Q e) (fun i => K (port i)) := by
        apply (Extra.exact_projection I inj _).mpr
        exact ⟨K,⟨h,fun _ => Iff.rfl⟩,fun L f => projected_unique I f.1 h f.2⟩
      obtain ⟨l,hl,ok,eq⟩ := decode sol
      refine ⟨l,(accept e ba ha hl).mp ok,?_⟩
      have ks := ((kernel_nor _ _).mp h s).mpr (fun ⟨vv,r,_⟩ => I.sink vv r)
      funext v
      apply propext
      constructor
      · rintro (rfl|⟨i,rfl,m⟩)
        · exact ks
        · rw [←eq] at m; exact m
      · intro hv
        by_cases vs : v=s
        · exact .inl vs
        by_cases f : ∃ i, v = port i
        · obtain ⟨i,rfl⟩ := f
          exact .inr ⟨i,rfl,by rw [←eq]; exact hv⟩
        · exact (h.1 v s hv ks (I.guard v vs (fun i g => f ⟨i,g⟩))).elim
    · rintro ⟨l,h,rfl⟩
      have ok := (accept e ba ha (Nat.lt_trans h bound)).mpr h
      obtain ⟨L,⟨k,pr⟩,_⟩ := (Extra.exact_projection I inj _).mp (canonical _ _ l ok)
      have eq : select s port (pair a b) l = L := by
        funext v
        apply propext
        have ls := ((kernel_nor _ _).mp k s).mpr (fun ⟨vv,r,_⟩ => I.sink vv r)
        constructor
        · rintro (rfl|⟨i,rfl,m⟩)
          · exact ls
          · exact (pr i).mpr m
        · intro hv
          by_cases vs : v=s
          · exact .inl vs
          by_cases f : ∃ i, v = port i
          · obtain ⟨i,rfl⟩ := f; exact .inr ⟨i,rfl,(pr i).mp hv⟩
          exact (k.1 v s hv ls (I.guard v vs (fun i g => f ⟨i,g⟩))).elim
      rw [eq]; exact k


theorem nested {a b : Nat} {R' : V → V → Prop} (ba : b ≤ a) (ha : a < 2^n)
    (I : Interface R s port (J (pair a b)) (Q true))
    (I' : Interface R' s port (J (pair a b)) (Q false))
    (inj : ∀ {i j}, port i = port j → i = j)
    (K : V → Prop) :
    Kernel R' K ↔ Kernel R K ∧ K (port (z true (Fin.last n))) := by
  rw [(count ba ha I inj).2.2,(count ba ha I' inj).2.2]
  have hb : b < 2^n := by omega
  have read (l) (h : l < a) :
      select s port (pair a b) l (port (z true (Fin.last n))) ↔ l < b := by
    rw [atPort _ inj I.distinct]
    simp [val,Low,pair,Nat.mod_eq_of_lt (Nat.lt_trans h ha),Nat.mod_eq_of_lt hb]
  simp only [listing,List.mem_map,List.mem_range,if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨l,h,rfl⟩
    exact ⟨⟨l,by omega,rfl⟩,(read l (by omega)).mpr h⟩
  · rintro ⟨⟨l,h,rfl⟩,k⟩
    exact ⟨l,(read l h).mp k,rfl⟩

-- A literal compact realization whenever alpha lacks a loop but has a successor.
-- Every wire has colour alpha. Only the relay's last arc changes.
namespace Literal
open Survival
open Bridge (Base LS Reach literalLS)
inductive Node (n : Nat) where
 | pin (i : P n) | sink | relay
open Node
variable {C : Type} {H : C → C → Prop} {α δ : C}
def base (t : T) (c : C) : Node n → Node n → C → Prop
 | pin i, pin j, f => J t i j ∧ f = c
 | _,_,_ => False

theorem bare (t : T) (c : C) :
    Base (base (n:=n) t c) relay sink where
  sep := by simp
  freshIn := by intro i f; cases i <;> simp [base]
  freshOut := by intro i f; simp [base]
  sink := by intro i f; simp [base]

theorem old (t : T) (ban : ¬ H α α) (i j : Node n) :
    Reach (base t α) H i j ↔ base t α i j α := by
  have color : ∀ m k : Node n, ∀ f, base t α m k f → f = α := by
    intro m k f
    cases m <;> cases k <;> simp [base] <;> grind
  constructor
  · rintro ⟨m,f,l,h,r,_⟩
    obtain rfl := color _ _ _ r
    cases h with
    | start => exact r
    | step _ e turn _ => rw [color _ _ _ e] at turn; exact (ban turn).elim
  · intro r
    have ne : j ≠ i := by
      rintro rfl
      cases j with
      | pin k => exact simple t k r.1
      | _ => simp [base] at r
    exact ⟨_,_,_,.start _,r,by simp [ne]⟩

def graph (t : T) (c d : C) (e : Bool) : Node n → Node n → C → Prop :=
  LS (base t c) (pin (u true)) relay sink c (if e then d else c)

theorem closure (t : T) (ban : ¬ H α α) (yes : H α δ) (e : Bool) (i j : Node n) :
    Reach (graph t α δ e) H i j ↔ base t α i j α ∨ (i=relay ∧ j=sink) ∨
      (i=pin (u true) ∧ (j=relay ∨ (j=sink ∧ e=true))) := by
  have bl : ∀ y f, base (n:=n) t α y (pin (u true)) f → ¬ H f α := by
    intro y f
    cases y <;> simp [base] <;> grind
  unfold graph
  rw [literalLS (bare t α) (by simp) (by simp)]
  unfold viaLS
  rw [old t ban,blocked _ _ bl]
  cases e <;> simp [yes,ban]

theorem ports (t : T) (ban : ¬ H α α) (yes : H α δ) (e : Bool) :
    Interface (Reach (graph (n:=n) t α δ e) H) sink pin (J t) (Q e) where
  sink := by intro i; simp [closure t ban yes,base]
  distinct := by simp
  guard := by
    intro i ne no
    cases i with
    | sink => exact (ne rfl).elim
    | pin k => exact (no k rfl).elim
    | relay => simp [closure t ban yes]
  wires := by intro i j; simp [closure t ban yes,base]
  inputs := by intro i; simp [closure t ban yes,base,Q]

theorem edit (t : T) (ban : ¬ H α α) (yes : H α δ) (i j : Node n) :
    (Reach (graph t α δ true) H i j ↔ Reach (graph t α δ false) H i j ∨
      (i=pin (u true) ∧ j=sink)) ∧
    ¬ Reach (graph (n:=n) t α δ false) H (pin (u true)) sink := by
  simp [closure t ban yes,base]
  grind

theorem concrete {a b : Nat} (ba : b ≤ a) (ha : a < 2^n)
    (ban : ¬ H α α) (yes : H α δ) (e : Bool) :
    (listing (n:=n) sink pin a b e).Nodup ∧
    (listing (n:=n) sink pin a b e).length = (if e then a else b) ∧
    ∀ K, Kernel (Reach (graph (n:=n) (pair a b) α δ e) H) K ↔
      K ∈ listing sink pin a b e :=
  count ba ha (ports _ ban yes e) (by simp)

theorem filter {a b : Nat} (ba : b ≤ a) (ha : a < 2^n)
    (ban : ¬ H α α) (yes : H α δ) (K : Node n → Prop) :
    Kernel (Reach (graph (pair a b) α δ false) H) K ↔
    Kernel (Reach (graph (pair a b) α δ true) H) K ∧ K (pin (z true (Fin.last n))) :=
  nested ba ha (ports _ ban yes true) (ports _ ban yes false) (by simp) K
end Literal
end Exact

