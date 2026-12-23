import IGBlueprint.Lib.N29_4FinReg

/-! # Node 29.4: the fair processes read off at infinity -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
open QuantumZipper (greenH)
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Wb : Ω → ℝ≥0 → ℝ} {e : Ω → ℝ} {M : ℝ} {ω : Ω}
  {q b : ℝ}

/-- The point value of the mean along the path. -/
def Np (X : Ω → HalfPath) (q : ℝ) (w : Word) (b : ℝ) (Wb : Ω → ℝ≥0 → ℝ) (e : Ω → ℝ) (z : ℂ)
    (ω : Ω) (s : ℝ≥0) : ℝ := Nz (X ω) q w b s (Wb ω s) (e ω) z

theorem Pre.regGr (h : Pre P F X w G Wb e) (hw : w.legal) (hM : A0 w ≤ M) {z v : ℂ}
    (hz : 50 * M ≤ z.im) (hv : 50 * M ≤ v.im) (hd : 2 < ‖z - v‖) :
    Reg P F G (Sg X w G Wb e M) (fun ω s => greenH (Gf (X ω) s z) (Gf (X ω) s v)) := by
  have hM1 := (A0_ge w).trans hM
  have hco : ∀ ω ∈ G, ContinuousOn (fun s => greenH (Gf (X ω) s z) (Gf (X ω) s v))
      (Iic (Sg X w G Wb e M ω)) := fun ω hω => by
    have ha := h.val ω hω
    have hη := h.bdM hw hM hω
    have him : ∀ u : ℂ, 50 * M ≤ u.im → ∀ s ∈ Iic (Sg X w G Wb e M ω), 0 < (Gf (X ω) s u).im :=
      fun u hu s hs => by
        have := im_far' ha hM1 (fun r hr => hη r (hr.trans hs)) le_rfl (z := u) hu
        linarith
    exact greenH_cont (Gf_cont ha hM1 hη hz) (Gf_cont ha hM1 hη hv) (him z hz) (him v hv)
      fun s hs he => by
        have := sep_far ha hM1 (fun r hr => hη r (hr.trans hs)) hz hv
        rw [he, sub_self, norm_zero] at this
        linarith
  refine ⟨?_, hco, _, fun ω hω s hs => h.greenB hw hω hM hs hz hv hd⟩
  refine measurable_stopped_of_agree (𝓖 := nullAugmented F P) (K := fun s ω =>
    greenH (if ω ∈ G ∧ z ∈ QH \ Kf (X ω) s then Gf (X ω) s z else 0)
      (if ω ∈ G ∧ v ∈ QH \ Kf (X ω) s then Gf (X ω) s v else 0))
    (X := fun s ω => greenH (Gf (X ω) s z) (Gf (X ω) s v))
    (h.Sst hw M) (fun s => ?_) (h.Gt 0) 0 (fun ω hω s hs => ?_) hco
  · have h1 := h.mGf s z
    have h2 := h.mGf s v
    unfold QuantumZipper.greenH
    exact (Real.measurable_log.comp (measurable_norm.comp
      (h1.sub (Complex.continuous_conj.measurable.comp h2)))).sub
      (Real.measurable_log.comp (measurable_norm.comp (h1.sub h2)))
  · have hb := fun r hr => h.bdM hw hM hω r (le_trans hr hs)
    rw [if_pos ⟨hω, h.mem_high hω hM1 hb hz⟩, if_pos ⟨hω, h.mem_high hω hM1 hb hv⟩]

theorem kI_im (k : ℕ) : (((k : ℝ) : ℂ) * Complex.I).im = k := by simp

section
variable (hc : Core P F X q w b G Wb e) (hw : w.legal) (hq : 0 < q) (hM : A0 w ≤ M)
include hc hw hq hM

theorem fairN {z : ℂ} (hz : 200 * M ≤ z.im) :
    Fair P F G (Sg X w G Wb e M) (Np X q w b Wb e z) :=
  { hc.regN hw hq hM (z := z) (by linarith [A0_ge w]) with
    fair := fun θ hθ hle => by
      obtain ⟨c₀, h1⟩ := hc.fair1 z
      exact (h1 M hM hz θ hθ hle).trans (h1 M hM hz _ st_zero fun ω => zero_le).symm }

theorem fairG {z v : ℂ} (hz : 200 * M ≤ z.im) (hv : 200 * M ≤ v.im) (hd : 2 < ‖z - v‖) :
    Fair P F G (Sg X w G Wb e M) (fun ω s => Np X q w b Wb e z ω s * Np X q w b Wb e v ω s +
      greenH (Gf (X ω) s z) (Gf (X ω) s v)) :=
  { ((hc.regN (b := b) hw hq hM (z := z) (by linarith [A0_ge w])).mul
      (hc.regN (b := b) hw hq hM (z := v) (by linarith [A0_ge w]))).add
      (hc.toPre.regGr hw hM (z := z) (v := v) (by linarith [A0_ge w]) (by linarith [A0_ge w]) hd) with
    fair := fun θ hθ hle => by
      obtain ⟨c₀, h1⟩ := hc.fair2 z v hd
      exact (h1 M hM hz hv θ hθ hle).trans (h1 M hM hz hv _ st_zero fun ω => zero_le).symm }

omit hc hw hq hM in
theorem tendsto_of_rate {f : ℕ → ℝ} {l C : ℝ} {K : ℕ} (h : ∀ k ≥ K, |f k - l| ≤ C / k) :
    Tendsto f atTop (𝓝 l) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop K).mono fun k hk => h k hk) (tendsto_const_div_atTop_nhds_zero_nat C)

omit hc hq in
theorem read1 (h : Pre P F X w G Wb e) (hq : 0 < q) (hω : ω ∈ G) {s : ℝ≥0}
    (hs : s ≤ Sg X w G Wb e M ω) {k : ℕ} (hk : 100 * M ≤ k) :
    |(k : ℝ) * (Np X q w b Wb e (((k : ℝ) : ℂ) * Complex.I) ω s - K0 q w b) +
      2 * cc q * Al X w Wb e ω s| ≤ CA q w M / k := by
  have hM1 := (A0_ge w).trans hM
  have hη := fun r hr => h.bdM hw hM hω r (le_trans hr hs)
  exact N_read (h.val ω hω) hw hM1 hη hq (h.Wi ω hω s)
    (e_le (h.val ω hω) hw hM1 hη (h.Wi ω hω s) (h.bd hw hω hM hs).2) hk

omit hc hw hq hM in
theorem CA_nonneg (w : Word) (hq : 0 < q) (hM : 0 ≤ M) : 0 ≤ CA q w M := by
  have := UU_nonneg w hM
  have := EE_nonneg w hM
  have := Sw_nonneg w
  have := cc_pos hq
  unfold CA; positivity

variable [IsProbabilityMeasure P]

/-- **The first coefficient is fair.** -/
theorem fairA : Fair P F G (Sg X w G Wb e M) (Al X w Wb e) := by
  have hM1 := (A0_ge w).trans hM
  have hcc := cc_pos hq
  obtain ⟨K, hK⟩ := exists_nat_ge (200 * M)
  have hCA := CA_nonneg w hq (by linarith : 0 ≤ M)
  set f : ℕ → Ω → ℝ≥0 → ℝ := fun k ω s => (-(k : ℝ) / (2 * cc q)) *
    (Np X q w b Wb e (((k : ℝ) : ℂ) * Complex.I) ω s) + (k : ℝ) * K0 q w b / (2 * cc q) with hf
  have hrate : ∀ k ≥ K, ∀ ω ∈ G, ∀ s ≤ Sg X w G Wb e M ω,
      |f k ω s - Al X w Wb e ω s| ≤ CA q w M / (2 * cc q) / k := by
    intro k hk ω hω s hs
    have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    have h1 := read1 hw hM hc.toPre hq hω hs (b := b) (k := k) (by linarith)
    have e1 : f k ω s - Al X w Wb e ω s = -((k : ℝ) * (Np X q w b Wb e (((k : ℝ) : ℂ) * Complex.I) ω s -
        K0 q w b) + 2 * cc q * Al X w Wb e ω s) / (2 * cc q) := by
      simp only [hf]; field_simp; ring
    rw [e1, abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * cc q), div_right_comm]
    gcongr
  have hKk : ∀ k ≥ K, (200 : ℝ) * M ≤ k := fun k hk => hK.trans (by exact_mod_cast hk)
  refine Fair.lim (f' := f) (K := K) hc.ae (fun k hk => ?_) (hc.regA hw hM)
    (C := CA q w M / (2 * cc q) + M) (fun k hk ω hω s hs => ?_)
    fun ω hω s hs => tendsto_of_rate fun k hk => hrate k hk ω hω s hs
  · exact ((fairN hc hw hq hM (by rw [kI_im]; exact hKk k hk)).cmul _).add hc.ae (Fair.const hc.Gt _)
  · have h1 := hrate k hk ω hω s hs
    have h2 := (hc.bd hw hω hM hs).2
    have h3 : CA q w M / (2 * cc q) / k ≤ CA q w M / (2 * cc q) :=
      div_le_self (by positivity) (by linarith [hKk k hk])
    calc |f k ω s| = |(f k ω s - Al X w Wb e ω s) + Al X w Wb e ω s| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

/-- **The mixed fair process.** -/
theorem fairAN {v : ℂ} (hv : 200 * M ≤ v.im) :
    Fair P F G (Sg X w G Wb e M) (fun ω s => cc q * (Al X w Wb e ω s * Np X q w b Wb e v ω s) -
      (Gf (X ω) s v).im) := by
  have hM1 := (A0_ge w).trans hM
  have hcc := cc_pos hq
  have hv0 : 0 < v.im := by linarith
  have hvn : 0 < ‖v‖ := by linarith [im_le_norm (z := v)]
  obtain ⟨K, hK⟩ := exists_nat_ge (max (200 * M) (2 * ‖v‖ + 3))
  have hKk : ∀ k ≥ K, (200 : ℝ) * M ≤ k ∧ 2 * ‖v‖ + 3 ≤ k := fun k hk => by
    have : (K : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨(le_max_left _ _).trans (hK.trans this), (le_max_right _ _).trans (hK.trans this)⟩
  have hCA := CA_nonneg w hq (by linarith : 0 ≤ M)
  set N := Np X q w b Wb e with hN
  set S := Sg X w G Wb e M with hS
  set z : ℕ → ℂ := fun k => ((k : ℝ) : ℂ) * Complex.I with hz
  have hdist : ∀ k ≥ K, 2 < ‖z k - v‖ := fun k hk => by
    have h1 := norm_sub_norm_le (z k) v
    have h2 : ‖z k‖ = k := by simp [hz]
    rw [h2] at h1
    linarith [(hKk k hk).2]
  set f : ℕ → Ω → ℝ≥0 → ℝ := fun k ω s => (-(k : ℝ) / 2) *
    (N (z k) ω s * N v ω s + greenH (Gf (X ω) s (z k)) (Gf (X ω) s v)) +
      ((k : ℝ) * K0 q w b / 2) * N v ω s with hf
  have e1 : ∀ k ω s, f k ω s = -(1 / 2) * (((k : ℝ) * (N (z k) ω s - K0 q w b)) * N v ω s +
      (k : ℝ) * greenH (Gf (X ω) s (z k)) (Gf (X ω) s v)) := fun k ω s => by
    simp only [hf]; ring
  have hη := fun (ω : Ω) (hω : ω ∈ G) (s : ℝ≥0) (hs : s ≤ S ω) (r : ℝ≥0) (hr : r ≤ s) =>
    hc.toPre.bdM hw hM hω r (hr.trans hs)
  have hNb : ∀ ω ∈ G, ∀ s ≤ S ω, |N v ω s| ≤ CN q w b M := fun ω hω s hs =>
    hc.NzB hw hq hω hM hs (by linarith)
  have hread : ∀ k ≥ K, ∀ ω ∈ G, ∀ s ≤ S ω,
      |(k : ℝ) * (N (z k) ω s - K0 q w b) + 2 * cc q * Al X w Wb e ω s| ≤ CA q w M / k :=
    fun k hk ω hω s hs => read1 hw hM hc.toPre hq hω hs (by linarith [(hKk k hk).1])
  refine Fair.lim (f' := f) (K := K) hc.ae (fun k hk => ?_) ?_
    (C := 1 / 2 * ((CA q w M + 2 * cc q * M) * CN q w b M + 32 * ‖v‖)) (fun k hk ω hω s hs => ?_)
    fun ω hω s hs => ?_
  · exact ((fairG hc hw hq hM (by rw [kI_im]; exact (hKk k hk).1) hv (hdist k hk)).cmul _).add hc.ae
      ((fairN hc hw hq hM hv).cmul _)
  · have h1 := ((hc.regA hw hM).mul (hc.regN (b := b) hw hq hM (z := v) (by linarith))).cmul (cc q)
    have h2 := (hc.regG hw hM (z := v) (by linarith)).1.cmul (-1)
    have h3 := h1.add h2
    refine ⟨fun t => ?_, fun ω hω => ?_, ?_⟩
    · convert h3.meas t using 2; funext s; simp only [N, Np]; ring
    · convert h3.cont ω hω using 2; simp only [N, Np]; ring
    · obtain ⟨C, hC⟩ := h3.bdd
      refine ⟨C, fun ω hω s hs => ?_⟩
      convert hC ω hω s hs using 2; simp only [N, Np]; ring
  · rw [e1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hk0 : (1 : ℝ) ≤ k := by linarith [(hKk k hk).1]
    have h1 := (green_read (hc.val ω hω) hM1 (hη ω hω s hs) (v := v) (by linarith)).1 k
      (by linarith [(hKk k hk).1]) (by linarith [(hKk k hk).2])
    have h2 : |(k : ℝ) * (N (z k) ω s - K0 q w b)| ≤ CA q w M + 2 * cc q * M := by
      have h3 := hread k hk ω hω s hs
      have h4 : |2 * cc q * Al X w Wb e ω s| ≤ 2 * cc q * M := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hc.bd hw hω hM hs).2 (by positivity)
      have h5 : CA q w M / k ≤ CA q w M := div_le_self hCA hk0
      calc _ = |((k : ℝ) * (N (z k) ω s - K0 q w b) + 2 * cc q * Al X w Wb e ω s) -
            2 * cc q * Al X w Wb e ω s| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (by linarith)
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ h1)) (by norm_num)
    rw [abs_mul]
    exact mul_le_mul h2 (hNb ω hω s hs) (abs_nonneg _) ((abs_nonneg _).trans h2)
  · have h1 : Tendsto (fun k : ℕ => (k : ℝ) * (N (z k) ω s - K0 q w b)) atTop
        (𝓝 (-(2 * cc q * Al X w Wb e ω s))) := tendsto_of_rate (C := CA q w M) (K := K) fun k hk => by
      rw [sub_neg_eq_add]; exact hread k hk ω hω s hs
    have h2 := (green_read (hc.val ω hω) hM1 (hη ω hω s hs) (v := v) (by linarith)).2
    have h3 := ((h1.mul_const (N v ω s)).add h2).const_mul (-(1 / 2) : ℝ)
    have e2 : -(1 / 2) * (-(2 * cc q * Al X w Wb e ω s) * N v ω s + 2 * (Gf (X ω) s v).im) =
        cc q * (Al X w Wb e ω s * N v ω s) - (Gf (X ω) s v).im := by ring
    rw [e2] at h3
    exact h3.congr fun k => (e1 k ω s).symm

/-- **The square of the first coefficient minus the capacity is fair.** -/
theorem fairAA : Fair P F G (Sg X w G Wb e M) (fun ω s => cc q ^ 2 * Al X w Wb e ω s ^ 2 -
    ((X ω).cap s : ℝ)) := by
  have hM1 := (A0_ge w).trans hM
  have hcc := cc_pos hq
  obtain ⟨K, hK⟩ := exists_nat_ge (200 * M)
  have hKk : ∀ k ≥ K, (200 : ℝ) * M ≤ k := fun k hk => hK.trans (by exact_mod_cast hk)
  have hCA := CA_nonneg w hq (by linarith : 0 ≤ M)
  set N := Np X q w b Wb e with hN
  set S := Sg X w G Wb e M with hS
  set z : ℕ → ℂ := fun k => ((k : ℝ) : ℂ) * Complex.I with hz
  set f : ℕ → Ω → ℝ≥0 → ℝ := fun k ω s => (-(k : ℝ) / 2) *
    (cc q * (Al X w Wb e ω s * N (z k) ω s) - (Gf (X ω) s (z k)).im) +
      (((k : ℝ) * K0 q w b * cc q / 2) * Al X w Wb e ω s + -(k : ℝ) ^ 2 / 2) with hf
  have e1 : ∀ k ω s, f k ω s = -(1 / 2) * (cc q * Al X w Wb e ω s * ((k : ℝ) * (N (z k) ω s - K0 q w b)) -
      (k : ℝ) * ((Gf (X ω) s (z k)).im - k)) := fun k ω s => by
    simp only [hf]; ring
  have hη := fun (ω : Ω) (hω : ω ∈ G) (s : ℝ≥0) (hs : s ≤ S ω) (r : ℝ≥0) (hr : r ≤ s) =>
    hc.toPre.bdM hw hM hω r (hr.trans hs)
  set D := cc q * M * CA q w M + 12 * M ^ 3 with hD
  have hrate : ∀ k ≥ K, ∀ ω ∈ G, ∀ s ≤ S ω,
      |f k ω s - (cc q ^ 2 * Al X w Wb e ω s ^ 2 - ((X ω).cap s : ℝ))| ≤ (1 / 2 * D) / k := by
    intro k hk ω hω s hs
    have h1 := read1 hw hM hc.toPre hq hω hs (b := b) (k := k) (by linarith [hKk k hk])
    have h2 := J_read (hc.val ω hω) hM1 (hη ω hω s hs) (k := k) (by linarith [hKk k hk])
    have h3 := (hc.bd hw hω hM hs).2
    have e2 : f k ω s - (cc q ^ 2 * Al X w Wb e ω s ^ 2 - ((X ω).cap s : ℝ)) =
        -(1 / 2) * (cc q * Al X w Wb e ω s * ((k : ℝ) * (N (z k) ω s - K0 q w b) +
          2 * cc q * Al X w Wb e ω s) - ((k : ℝ) * ((Gf (X ω) s (z k)).im - k) + 2 * (X ω).cap s)) := by
      rw [e1]; ring
    rw [e2, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by norm_num)
    rw [hD, add_div]
    refine add_le_add ?_ h2
    rw [abs_mul, abs_mul, abs_of_pos hcc, mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 hcc.le) h1 (abs_nonneg _) (by positivity)
  have hreg : Reg P F G S (fun ω s => cc q ^ 2 * Al X w Wb e ω s ^ 2 - ((X ω).cap s : ℝ)) := by
    have h3 := (((hc.regA hw hM).mul (hc.regA hw hM)).cmul (cc q ^ 2)).add
      ((hc.regC hw hM).cmul (-1))
    refine ⟨fun t => ?_, fun ω hω => ?_, ?_⟩
    · convert h3.meas t using 2; funext s; ring
    · convert h3.cont ω hω using 2; ring
    · obtain ⟨C, hC⟩ := h3.bdd
      refine ⟨C, fun ω hω s hs => ?_⟩
      convert hC ω hω s hs using 2; ring
  obtain ⟨C, hC⟩ := hreg.bdd
  refine Fair.lim (f' := f) (K := K) hc.ae (fun k hk => ?_) hreg
    (C := 1 / 2 * D + C) (fun k hk ω hω s hs => ?_)
    fun ω hω s hs => tendsto_of_rate fun k hk => hrate k hk ω hω s hs
  · exact ((fairAN hc hw hq hM (by rw [kI_im]; exact hKk k hk)).cmul _).add hc.ae
      (((fairA hc hw hq hM).cmul _).add hc.ae (Fair.const hc.Gt _))
  · have h1 := hrate k hk ω hω s hs
    have h2 := hC ω hω s hs
    have hD0 : 0 ≤ D := by positivity
    have h3 : (1 / 2 * D) / k ≤ 1 / 2 * D := div_le_self (by positivity) (by linarith [hKk k hk])
    calc |f k ω s| = |(f k ω s - (cc q ^ 2 * Al X w Wb e ω s ^ 2 - ((X ω).cap s : ℝ))) +
          (cc q ^ 2 * Al X w Wb e ω s ^ 2 - ((X ω).cap s : ℝ))| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end

end IGBlueprint.Lib.N29_4Fin
