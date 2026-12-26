import Mathlib.Data.Nat.Choose.Factorization

namespace E1094

def historical : List (ℕ × ℕ) :=
  [(7,3),(13,4),(14,4),(23,5),(62,6),(44,8),(46,10),(47,10),
   (74,10),(94,10),(95,10),(47,11),(241,16),(284,28)]

def Exc (n k : ℕ) : Prop :=
  0 < k ∧ 2*k ≤ n ∧ max (n/k) k < (n.choose k).minFac

theorem noCarry {n k p e : ℕ} (h : Exc n k) (hp : p.Prime)
    (hb : p ≤ max (n/k) k) (he : 0 < e) : k % p^e ≤ n % p^e := by
  have hk : k ≤ n := by have := h.2.1; omega
  have hnd : ¬ p ∣ n.choose k := fun hd =>
    (not_lt_of_ge (le_trans (Nat.minFac_le_of_dvd hp.two_le hd) hb)) h.2.2
  have hz := Nat.factorization_eq_zero_of_not_dvd hnd
  rw [Nat.factorization_choose (b := Nat.log p n + e + 1) hp hk (by omega)] at hz
  have hlt : k % p^e + (n-k) % p^e < p^e := by
    by_contra! hge
    have hm : e ∈ (Finset.Ico 1 (Nat.log p n + e + 1)).filter
        (fun i => p^i ≤ k % p^i + (n-k) % p^i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), hge⟩
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨e,hm⟩)) hz
  have hh := Nat.add_mod k (n-k) (p^e)
  rw [Nat.add_sub_of_le hk, Nat.mod_eq_of_lt hlt] at hh
  rw [hh]; exact Nat.le_add_right _ _

-- A positive return value certifies an entire half-open interval.
def jump (n k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p,e)::xs =>
    let t := k % p^e - n % p^e
    if t > 0 ∧ 0 < e ∧ p ≤ max (n/k) k ∧ p.Prime then t else jump n k xs

theorem jump_sound {n k m : ℕ} (h : Exc m k) (hn : n ≤ m) (xs) :
    n + jump n k xs ≤ m := by
  induction xs with
  | nil => simpa [jump]
  | cons pe xs ih =>
    obtain ⟨p,e⟩ := pe
    simp only [jump]
    split
    · rename_i ht
      have b : n/k ≤ m/k := Nat.div_le_div_right hn
      have hc := noCarry h ht.2.2.2 (le_trans ht.2.2.1 (max_le_max b (le_refl k))) ht.2.1
      by_contra! bad
      have lt : n % p^e + (m-n) < p^e := by
        have := Nat.mod_lt k (pow_pos ht.2.2.2.pos e)
        omega
      have eq := Nat.add_mod n (m-n) (p^e)
      rw [Nat.add_sub_of_le hn, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) lt),
          Nat.mod_eq_of_lt lt] at eq
      omega
    · exact ih

def clocks : List (ℕ × ℕ) :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97].flatMap
    fun p => ((List.range 21).reverse.map fun i => (p,i+1)).filter fun pe => pe.1^pe.2 ≤ 2000000

def panel (k : ℕ) := (clocks.filter fun pe => k < pe.1^pe.2 && pe.1^pe.2 ≤ 4*k) ++ clocks

def step (n k : ℕ) (xs : List (ℕ × ℕ)) :=
  let t := jump n k xs
  if t > 0 then t else
  if (n,k) ∈ historical then 1 else
  let u := jump n k [((n/k).minFac,1)]
  if u > 0 then u else jump n k ((List.range (n/k+1)).map fun i => (i,1))

theorem step_sound {n k m : ℕ} (h : Exc m k) (hn : n ≤ m)
    (hu : (m,k) ∉ historical) (xs) : n + step n k xs ≤ m := by
  simp only [step]
  split
  · exact jump_sound h hn _
  · split
    · have : n ≠ m := by intro he; subst n; contradiction
      omega
    · split <;> exact jump_sound h hn _

def scan (k bound : ℕ) (xs : List (ℕ × ℕ)) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, n =>
    if n > bound then true else
    let t := step n k xs
    if t = 0 then false else scan k bound xs fuel (n+t)

theorem scan_sound {m k B : ℕ} (h : Exc m k) (hm : m ≤ B) (hu : (m,k) ∉ historical)
    (xs fuel n) (hn : n ≤ m) : scan k B xs fuel n = false := by
  induction fuel generalizing n with
  | zero => rfl
  | succ f ih =>
    simp only [scan, ite_eq_right (show ¬ n > B by omega)]
    split
    · rfl
    · exact ih _ (step_sound h hn hu xs)

def check (B : ℕ) := (List.range (B/2+1)).all fun k =>
  k < 2 || scan k B (panel k) (B+2) (2*k)

theorem classify {m k B : ℕ} (hc : check B = true) (hm : m ≤ B) (h : Exc m k) :
    (m,k) ∈ historical := by
  have h2 := h.2.1
  have hk : 2 ≤ k := by
    have hp := h.1
    by_contra! bad
    have he : k = 1 := by omega
    have hh := h.2.2
    rw [he, Nat.choose_one_right, Nat.div_one] at hh
    have := Nat.minFac_le (n := m) (by omega)
    omega
  have hx := List.all_eq_true.mp hc k (List.mem_range.mpr (by omega))
  by_contra hu
  simp [show ¬ k < 2 by omega, scan_sound h hm hu (panel k) (B+2) (2*k) h2] at hx

end E1094
theorem bound : E1094.check 100000 = true := by native_decide
theorem no_fifteenth {n k : ℕ} (hn : n ≤ 100000) (h : E1094.Exc n k) :
    (n,k) ∈ E1094.historical :=
  E1094.classify bound hn h

#print axioms E1094.classify
#print axioms no_fifteenth
namespace E1094

def memberCheck (x : ℕ × ℕ) : Bool :=
  let n := x.1
  let k := x.2
  decide (0 < k ∧ 2*k ≤ n ∧ max (n/k) k <
    (n.factorial / (k.factorial * (n-k).factorial)).minFac)

theorem all_listed : historical.all memberCheck = true := by native_decide

theorem listed_exc {n k : ℕ} (h : (n,k) ∈ historical) : Exc n k := by
  have hx := List.all_eq_true.mp all_listed (n,k) h
  simp only [memberCheck, decide_eq_true_eq] at hx
  have hk : k ≤ n := by have := hx.2.1; omega
  unfold Exc
  rw [Nat.choose_eq_factorial_div_factorial hk]
  exact hx
end E1094

theorem exact_column_triangle {n k : ℕ} (hn : n ≤ 100000) :
    E1094.Exc n k ↔ (n,k) ∈ E1094.historical :=
  ⟨no_fifteenth hn, E1094.listed_exc⟩

-- Every prime power in the central multiple passes the residue cap.
theorem cap_condition {n k p e : ℕ} (h : E1094.Exc n k) (hp : p.Prime)
    (he : 0 < e) (hd : p^e ∣ k*(n/k)) :
    p^e ≤ k ∧ k % p^e ≤ (n%k) % p^e := by
  have hk := h.1
  have hn := h.2.1
  have hd1 : p ∣ k*(n/k) := dvd_trans (dvd_pow_self p (by omega : e ≠ 0)) hd
  have hb : p ≤ max (n/k) k := by
    rcases hp.dvd_mul.mp hd1 with d|d
    · exact le_trans (Nat.le_of_dvd hk d) (le_max_right _ _)
    · exact le_trans (Nat.le_of_dvd (Nat.div_pos (by omega) hk) d) (le_max_left _ _)
  have hc := E1094.noCarry h hp hb he
  have eq : n % p^e = (n%k) % p^e := by
    calc
      _ = (n%k + k*(n/k)) % p^e := congrArg (· % p^e) (Nat.mod_add_div n k).symm
      _ = _ := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
  rw [eq] at hc
  refine ⟨?_,hc⟩
  by_contra! bad
  rw [Nat.mod_eq_of_lt bad] at hc
  exact (not_le_of_gt (Nat.mod_lt n hk)) (le_trans hc (Nat.mod_le _ _))

#print axioms exact_column_triangle
#print axioms cap_condition
-- The congruence used to shrink whole columns.
theorem successor_dvd {n k : ℕ} (h : E1094.Exc n k) (hb : k+1 ≤ n/k) :
    k+1 ∣ n+1 := by
  rw [← Nat.factorization_le_iff_dvd (by omega) (by omega)]
  intro p
  by_cases hp : p.Prime
  · let e := (k+1).factorization p
    by_cases he : e = 0
    · change e ≤ _; rw [he]; exact Nat.zero_le _
    have hd : p^e ∣ k+1 := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (by omega)]
      rw [hp.factorization_pow]
      intro q
      by_cases hq : p = q
      · subst q; simp [e]
      · simp [hq]
    have hd1 : p ∣ k+1 := dvd_trans (dvd_pow_self p he) hd
    have hc := E1094.noCarry h hp
      (le_trans (Nat.le_of_dvd (by omega) hd1) (le_trans hb (le_max_left _ _))) (by omega : 0 < e)
    have lt := Nat.mod_lt k (pow_pos hp.pos e)
    have lt' := Nat.mod_lt n (pow_pos hp.pos e)
    have hh : k % p^e + 1 = p^e := by
      have hz := Nat.mod_eq_zero_of_dvd hd
      by_contra bad
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p^e from one_lt_pow₀ hp.one_lt he),
        Nat.mod_eq_of_lt (show k % p^e + 1 < p^e by omega)] at hz
      exact Nat.succ_ne_zero _ hz
    have hn : p^e ∣ n+1 := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
        Nat.mod_eq_of_lt (show 1 < p^e from one_lt_pow₀ hp.one_lt he),
        show n % p^e + 1 = p^e by omega, Nat.mod_self]
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) (by omega)] at hn
    simpa [hp.factorization_pow, e] using hn p
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

#print axioms successor_dvd
