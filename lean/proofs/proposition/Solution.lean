import Target
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else !(List.range 26).any (fun d => decide (2 ≤ d ∧ d * d ≤ n ∧ n % d = 0))

private theorem isPrimeFast_iff (n : ℕ) (hn : n < 676) :
    isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  split_ifs with hlt
  · simp only [false_iff]
    intro hp
    have := hp.two_le
    omega
  · push Not at hlt
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, decide_eq_true_eq, not_and]
    constructor
    · intro h
      rw [Nat.prime_def_lt']
      refine ⟨hlt, ?_⟩
      intro m hm1 hmlt hdiv
      by_cases hsq : m * m ≤ n
      · have hm26 : m < 26 := by nlinarith
        exact h m hm26 hm1 hsq (Nat.mod_eq_zero_of_dvd hdiv)
      · push Not at hsq
        obtain ⟨k, hk⟩ := hdiv
        have hk2 : 2 ≤ k := by
          by_contra hklt
          push Not at hklt
          interval_cases k <;> omega
        have hksq : k * k ≤ n := by nlinarith
        have hk26 : k < 26 := by nlinarith
        have hkdvd : k ∣ n := ⟨m, by linarith⟩
        exact h k hk26 hk2 hksq (Nat.mod_eq_zero_of_dvd hkdvd)
    · intro hp d _ hd2 hdsq hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith

private def primes659 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659]

private def checkStep (i : ℕ) : Bool :=
  let q := primes659.getD i 0
  let p := primes659.getD (i + 1) 0
  let r := primes659.getD (i + 2) 0
  decide (q < p ∧ p < r ∧ r ≤ 659) &&
  isPrimeFast q && isPrimeFast p && isPrimeFast r &&
  (List.range (p - q - 1)).all (fun t => !isPrimeFast (q + 1 + t)) &&
  (List.range (r - p - 1)).all (fun t => !isPrimeFast (p + 1 + t)) &&
  if p ∈ rocSpanList then
    decide (193 ^ (r - q) < 71 ^ (r - q) * (p * p))
  else
    decide (465 ^ (r - q) * (p * p) ≤ 1264 ^ (r - q))

private theorem checkAllSteps : (List.range 118).all checkStep = true := by
  decide

private theorem checkSortedStep :
    (List.range 56).all (fun i => decide (rocSpanList.getD i 0 < rocSpanList.getD (i + 1) 0)) = true := by
  decide

private theorem checkListInPrimes :
    rocSpanList.all (fun p =>
      decide (p ≤ 653) &&
      (List.range 118).any (fun i => decide (primes659.getD (i + 1) 0 = p))) = true := by
  decide

private theorem primes659_zero : primes659.getD 0 0 = 2 := by decide
private theorem primes659_118 : primes659.getD 118 0 = 653 := by decide

private theorem rocSpanList_strictMono :
    ∀ i j : ℕ, i < j → j < 57 → rocSpanList.getD i 0 < rocSpanList.getD j 0 := by
  have hstep : ∀ k < 56, rocSpanList.getD k 0 < rocSpanList.getD (k + 1) 0 := by
    intro k hk
    have h := List.all_eq_true.mp checkSortedStep k (List.mem_range.mpr hk)
    exact of_decide_eq_true h
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i = j
    · subst h
      exact hstep i (by omega)
    · exact lt_trans (ih (by omega) (by omega)) (hstep j (by omega))

private theorem spanTriple_of_step {i : ℕ} (hi : i < 118) :
    rocSpanTriple (primes659.getD i 0) (primes659.getD (i + 1) 0) (primes659.getD (i + 2) 0) := by
  have h := List.all_eq_true.mp checkAllSteps i (List.mem_range.mpr hi)
  unfold checkStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hqp, hpr, hr659⟩, hqP⟩, hpP⟩, hrP⟩, hmid1⟩, hmid2⟩, _⟩
  refine ⟨(isPrimeFast_iff _ (by omega)).mp hqP,
    (isPrimeFast_iff _ (by omega)).mp hpP,
    (isPrimeFast_iff _ (by omega)).mp hrP, hqp, hpr, ?_, ?_⟩
  · intro m hqm hmp hmP
    have hlt : m - (primes659.getD i 0 + 1) < primes659.getD (i + 1) 0 - primes659.getD i 0 - 1 := by omega
    have hfalse := hmid1 (m - (primes659.getD i 0 + 1)) hlt
    have heq : primes659.getD i 0 + 1 + (m - (primes659.getD i 0 + 1)) = m := by omega
    rw [heq] at hfalse
    have htrue := (isPrimeFast_iff m (by omega)).mpr hmP
    rw [htrue] at hfalse
    cases hfalse
  · intro m hpm hmr hmP
    have hlt : m - (primes659.getD (i + 1) 0 + 1) < primes659.getD (i + 2) 0 - primes659.getD (i + 1) 0 - 1 := by omega
    have hfalse := hmid2 (m - (primes659.getD (i + 1) 0 + 1)) hlt
    have heq : primes659.getD (i + 1) 0 + 1 + (m - (primes659.getD (i + 1) 0 + 1)) = m := by omega
    rw [heq] at hfalse
    have htrue := (isPrimeFast_iff m (by omega)).mpr hmP
    rw [htrue] at hfalse
    cases hfalse

private theorem prime_mem_primes659 {k : ℕ} (hk : k ≤ 118) :
    ∀ p : ℕ, p.Prime → p ≤ primes659.getD k 0 → ∃ j ≤ k, primes659.getD j 0 = p := by
  induction k with
  | zero =>
    intro p hp hle
    rw [primes659_zero] at hle
    have h2 := hp.two_le
    exact ⟨0, le_rfl, by rw [primes659_zero]; omega⟩
  | succ k ih =>
    intro p hp hle
    by_cases heq : p = primes659.getD (k + 1) 0
    · exact ⟨k + 1, le_rfl, heq.symm⟩
    · have hlt : p < primes659.getD (k + 1) 0 := lt_of_le_of_ne hle heq
      have htrip := spanTriple_of_step (by omega : k < 118)
      have hle_k : p ≤ primes659.getD k 0 := by
        by_contra hgt
        push Not at hgt
        exact htrip.2.2.2.2.2.1 p hgt hlt hp
      obtain ⟨j, hjk, hjp⟩ := ih (by omega) p hp hle_k
      exact ⟨j, by omega, hjp⟩

private theorem spanTriple_unique {q1 q2 p r1 r2 : ℕ}
    (h1 : rocSpanTriple q1 p r1) (h2 : rocSpanTriple q2 p r2) :
    q1 = q2 ∧ r1 = r2 := by
  rcases h1 with ⟨hq1, _, hr1, hq1p, hpr1, hmidq1, hmidr1⟩
  rcases h2 with ⟨hq2, _, hr2, hq2p, hpr2, hmidq2, hmidr2⟩
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmidq1 q2 hlt hq2p hq2
    · exact hmidq2 q1 hgt hq1p hq1
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmidr2 r1 hpr1 hlt hr1
    · exact hmidr1 r2 hpr2 hgt hr2

private theorem exp_one_lt_193_71 : Real.exp 1 < (193 : ℝ) / 71 := by
  have h := Real.exp_one_lt_d9
  linarith

private theorem exp_one_gt_1264_465 : (1264 : ℝ) / 465 < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private theorem shortSpan_iff_exp {q p r : ℕ} (hq : q < r) (hp : 0 < p) :
    ((r : ℝ) - (q : ℝ) < 2 * Real.log (p : ℝ)) ↔
      (Real.exp 1) ^ (r - q) < (p : ℝ) ^ 2 := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsub : ((r - q : ℕ) : ℝ) = (r : ℝ) - (q : ℝ) := Nat.cast_sub (le_of_lt hq)
  have hexp_lhs : Real.exp ((r : ℝ) - (q : ℝ)) = (Real.exp 1) ^ (r - q) := by
    rw [← hsub, ← Real.exp_nat_mul, mul_one]
  have hexp_rhs : Real.exp (2 * Real.log (p : ℝ)) = (p : ℝ) ^ 2 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hpR]
    norm_cast
  rw [← Real.exp_lt_exp, hexp_lhs, hexp_rhs]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨by decide, rocSpanList_strictMono, ?_⟩
  intro p
  constructor
  · intro hpMem
    have hchk := List.all_eq_true.mp checkListInPrimes p hpMem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hchk
    rcases hchk with ⟨hp653, i, hi, hip⟩
    refine ⟨hp653, primes659.getD i 0, primes659.getD (i + 2) 0, ?_, ?_⟩
    · rw [← hip]
      exact spanTriple_of_step hi
    · have hst := List.all_eq_true.mp checkAllSteps i (List.mem_range.mpr hi)
      unfold checkStep at hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      have hqp : primes659.getD i 0 < primes659.getD (i + 1) 0 := hst.1.1.1.1.1.1.1
      have hpr : primes659.getD (i + 1) 0 < primes659.getD (i + 2) 0 := hst.1.1.1.1.1.1.2.1
      have hqr : primes659.getD i 0 < primes659.getD (i + 2) 0 := lt_trans hqp hpr
      have hbound := hst.2
      simp only [hip, hpMem, ↓reduceIte] at hbound
      have hnat : 193 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) <
          71 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) * (p * p) :=
        of_decide_eq_true hbound
      have hpPos : 0 < p := by omega
      rw [shortSpan_iff_exp hqr hpPos]
      have h1 : (Real.exp 1) ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) <
          ((193 : ℝ) / 71) ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) := by
        exact pow_lt_pow_left₀ exp_one_lt_193_71 (le_of_lt (Real.exp_pos 1)) (by omega)
      have h2 : ((193 : ℝ) / 71) ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) < (p : ℝ) ^ 2 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        have hnatR : ((193 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) : ℕ) : ℝ) <
            ((71 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) * (p * p) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hnatR
        nlinarith
      exact lt_trans h1 h2
  · rintro ⟨hp653, q, r, htrip, hspan⟩
    have hpP : p.Prime := htrip.2.1
    have hqP : q.Prime := htrip.1
    have hqp : q < p := htrip.2.2.2.1
    have hpNe2 : p ≠ 2 := by
      have := hqP.two_le
      omega
    obtain ⟨j, hj118, hjp⟩ := prime_mem_primes659 le_rfl p hpP (by rw [primes659_118]; exact hp653)
    have hjPos : 0 < j := by
      by_contra hj0
      push Not at hj0
      have hjz : j = 0 := by omega
      subst hjz
      rw [primes659_zero] at hjp
      exact hpNe2 hjp.symm
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hi : i < 118 := by omega
    have htrip0 : rocSpanTriple (primes659.getD i 0) p (primes659.getD (i + 2) 0) := by
      rw [← hjp]
      exact spanTriple_of_step hi
    obtain ⟨hqeq, hreq⟩ := spanTriple_unique htrip htrip0
    subst hqeq
    subst hreq
    by_contra hpNotMem
    have hst := List.all_eq_true.mp checkAllSteps i (List.mem_range.mpr hi)
    unfold checkStep at hst
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    have hqr : primes659.getD i 0 < primes659.getD (i + 2) 0 :=
      lt_trans hst.1.1.1.1.1.1.1 hst.1.1.1.1.1.1.2.1
    have hbound := hst.2
    simp only [hjp, hpNotMem, ↓reduceIte] at hbound
    have hnat : 465 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) * (p * p) ≤
        1264 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) :=
      of_decide_eq_true hbound
    have hpPos : 0 < p := hpP.pos
    have hexp_lt : (Real.exp 1) ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) < (p : ℝ) ^ 2 :=
      (shortSpan_iff_exp hqr hpPos).mp hspan
    have h1 : ((1264 : ℝ) / 465) ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) <
        (Real.exp 1) ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) := by
      exact pow_lt_pow_left₀ exp_one_gt_1264_465 (by positivity) (by omega)
    have h2 : (p : ℝ) ^ 2 ≤ ((1264 : ℝ) / 465) ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have hnatR : ((465 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) * (p * p) : ℕ) : ℝ) ≤
          ((1264 ^ (primes659.getD (i + 2) 0 - primes659.getD i 0) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hnatR
      nlinarith
    linarith
