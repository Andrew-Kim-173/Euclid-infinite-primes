import Library.Basic
open Nat

-- Euclid's Theorem --

lemma factorial_pos (n : ℕ) : 0 < factorial n := by
  simple_induction n with k ih
  · rw[factorial]
    show 0 < 1
    exact zero_lt_one
  · calc
      (k+1) ! = (k+1) * k ! := by rw[factorial]
      _ ≥ (k+1) * 1 := mul_le_mul_left (k + 1) ih -- found by apply? -- rel did not work
      _ = k+1 := by rw[mul_one]
      _ > 0 := succ_pos k -- found by apply?

lemma factorial_factor {k n : ℕ} (h1 : 1 < k) (h2 : k ≤ n) : k ∣ factorial n := by
  simple_induction n with x ih
  · by_contra
    have hnot : False := by
      addarith[h1, h2]
    exact hnot
  · rw[factorial]
    rw[succ_eq_add_one]
    have h_or : k ≤ x ∨ k = x+1 := of_le_succ h2 -- found by apply?
    obtain klex | keqxsc := h_or
    · have kdvdx : k ∣ x ! := ih klex
      obtain ⟨c, hc⟩ := kdvdx
      have h3 : (x+1) * x ! = k*((x+1)*c) := by
        calc
          (x+1) * x ! = (x+1) * (k*c) := by rw[hc]
          _ = k*((x+1)*c) := by ring
      use ((x+1)*c)
      exact h3
    · rw[keqxsc]
      use (x !)
      rfl

lemma factor_of_not_prime
{p : ℕ} (hp : ¬ Prime p) (hp2 : 2 ≤ p) : ∃ m, 2 ≤ m ∧ m < p ∧ m ∣ p := by
  have H : ¬ (∀ (m : ℕ), 2 ≤ m → m < p → ¬m ∣ p)
  · intro H
    rw[Prime] at hp
    push_neg at hp
    obtain ⟨m, mdivp, mneq1, mneqp⟩ := hp hp2
    have ppos : p > 0 := by addarith[hp2]
    have mge1 : 1 ≤ m := pos_of_dvd_of_pos mdivp ppos
    have mge2 : 2 ≤ m := lt_of_le_of_ne mge1 mneq1.symm
    have mlep : m ≤ p := le_of_dvd ppos mdivp
    have mltp : m < p := lt_of_le_of_ne mlep mneqp
    have mndvdp : ¬ m ∣ p := H m mge2 mltp
    contradiction
  push_neg at H
  exact H

/-
 The lemma prime_factor is straight from the textbook section 6.4.2,
 but I included it so that the lemma factor_of_not_prime would not be obsolete.
-/
lemma prime_factor {n : ℕ} (nge2 : n ≥ 2) : ∃ p : ℕ, Prime p ∧ p ∣ n := by
  by_cases hn : Prime n
  · use n
    constructor
    · exact hn
    · use 1
      rw[mul_one]
  · obtain ⟨m, hmn, _, ⟨x, hx⟩⟩ := factor_of_not_prime hn nge2
    have ih : ∃ p, Prime p ∧ p ∣ m := prime_factor hmn -- inductive hypothesis
    obtain ⟨p, hp, y, hy⟩ := ih
    use p
    constructor
    · apply hp
    · use x * y
      calc n = m * x := hx
        _ = (p * y) * x := by rw [hy]
        _ = p * (x * y) := by ring

lemma succ_sub_self_eq_one {n : ℕ} : succ n - n = 1 := by
  simple_induction n with k ih
  · show succ 0 - 0 = 1
    rw[succ_eq_add_one]
  · calc
      (k+1) + 1 - (k+1) = succ (k+1) - succ k := by
        rw[succ_eq_add_one]
      _ = k+1 - k := by rw[succ_sub_succ]
      _ = 1 := by rw[ih]

lemma dvd_succ_dvd_one {p n: ℕ} (hp1 : p ∣ n) (hp2 : p ∣ n+1) : p ∣ 1 := by
  have hp3 : p ∣ n+1 - n := by
    obtain ⟨k, hk⟩ := hp1
    obtain ⟨c, hc⟩ := hp2
    use (c-k)
    have cgk : p*c > p*k := by
      addarith[hc, hk]
    cancel p at cgk
    calc
      (n+1) - n = p*c - p*k := by rw[hc, hk]
      _ = p*(c-k) := by
        rw[Nat.mul_sub_left_distrib]
  rw[← succ_eq_add_one] at hp3
  rw[succ_sub_self_eq_one] at hp3
  exact hp3

lemma prime_factor_gt_n {p n : ℕ} (hp : Prime p) (h_dvd : p ∣ factorial n + 1) : n < p := by
  by_contra ngep
  push_neg at ngep
  rw[Prime] at hp
  obtain ⟨pge2, primep⟩ := hp
  have pdivnfac : p ∣ n ! := factorial_factor pge2 ngep
  have pdiv1 : p ∣ 1 := dvd_succ_dvd_one pdivnfac h_dvd
  have ple1 : p ≤ 1 := Nat.le_of_dvd zero_lt_one pdiv1
  have plt2 : p < 2 := by
    calc
      p = p := by rfl
      _ ≤ 1 := by rel[ple1]
      _ < 2 := by numbers
  have hnot : ¬ 2 ≤ p := not_le_of_gt plt2
  contradiction

theorem Euclid (n : ℕ) : ∃ p, Prime p ∧ n < p := by
  let M := n ! + 1
  have nge1 : n ! ≥ 1 := Nat.factorial_pos n
  have Mge2 : M ≥ 2 := by
    have h_M_def : M = n ! + 1 := rfl
    rw [h_M_def]
    exact succ_le_succ nge1
  have Mgt1 : M > 1 := by
    calc
      M ≥ 2 := Mge2
      _ > 1 := by numbers
  obtain ⟨p, hp, pdivM⟩ := prime_factor Mge2
  have nltp : n < p := prime_factor_gt_n hp pdivM
  use p
  constructor
  · exact hp
  · exact nltp
