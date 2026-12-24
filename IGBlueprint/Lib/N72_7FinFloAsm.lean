import IGBlueprint.Lib.N72_7FinFloEnd
import IGBlueprint.Lib.N72_7FinFloLab
import IGBlueprint.Lib.N72_7FinFlmAsm

/-!
# Node 72.7, `OnceStep`: one path, and the assembly

`free_least`: while the path is at its least real value `y < 0` some point of the circle is free. Else let `T` be the first time without a free point. At `T` there is an access of `y`
above the mark, and `below` gives a real value `< y` between them, of a point which is neither visited nor free. `once`: the path does not return to `y`: after the return
(`LeftStep`) it would visit an access just to the left of the driver, whose value is real and `< y` (`below`). `onceStep_of`: `OnceStep` from the parts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N72_7Fin.Flo

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec radialCoverTip radialCoverTip_exp deck_eq_of_cover_exp_eq)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq coverStep continuousOn_backre continuous_coverTip)
open IGBlueprint.Lib.N72_3Fin.Roo (cv back_real)
open IGBlueprint.Lib.N47_2Fin (cont_real)
open IGBlueprint.Lib.N64_7Fin (step_self)
open IGBlueprint.Lib.N72_7Fin.Flk (Free Nic New tip_cv OnceStep free_near gap_zero force gap_ne_two)
open IGBlueprint.Lib.RadSew (shiftW)

variable {r : Radial}

/-- A free point was free before. -/
theorem free_anti {s t : ℝ≥0} {φ : ℝ} (hst : s ≤ t) (h : Free r t φ) : Free r s φ :=
  ⟨closure_mono (N20_2.radialDomain_anti hst) h.1, fun ⟨u, hu, e⟩ => h.2 ⟨u, ⟨hu.1, hu.2.trans hst⟩, e⟩⟩

/-- A free point of the lap `(-1, 0)`. -/
theorem free_lap (hA : AllGen r.W) {s : ℝ≥0} {φ : ℝ} (hf : Free r s φ) : ∃ e ∈ Ioo (-1 : ℝ) 0, Free r s e := by
  have hn : Free r s (Int.fract φ - 1) := by
    unfold Free
    rw [show r.W 0 + 2 * π * (Int.fract φ - 1) = r.W 0 + 2 * π * φ + 2 * π * ((-⌊φ⌋ - 1 : ℤ) : ℝ) by unfold Int.fract; push_cast; ring, cis_turn]
    exact hf
  have h0 : Int.fract φ ≠ 0 := fun h0 => hn.2 ⟨0, ⟨le_rfl, bot_le⟩, by
    show radialTip r.W 0 = _
    rw [N20_2.radialTip_time_zero (hA.gen0 0), h0, ← cis_turn (r.W 0) (-1)]; push_cast; ring_nf⟩
  exact ⟨_, ⟨by linarith [lt_of_le_of_ne (Int.fract_nonneg φ) h0.symm], by linarith [Int.fract_lt_one φ]⟩, hn⟩

theorem Rg.of (h : Nic r) : Rg r := ⟨h.gen, Flk.force h, Flk.gap_zero h⟩

theorem coe_div (x : ℝ) : ((r.W 0 + 2 * π * ((x - r.W 0) / (2 * π)) : ℝ) : ℂ) = x := by
  congr 1; field_simp; ring

/-- A lifted value of the path. -/
theorem cv_real {u : ℝ≥0} {b : ℝ} (h : radialCoverTip r.W u = b) : cv r u = (((b - r.W 0) / (2 * π) : ℝ) : ℂ) := by
  have h2p : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h8 := tip_cv (r := r) u
  rw [h] at h8
  push_cast at h8 ⊢
  rw [eq_div_iff h2p]; linear_combination -h8

/-- A visited point of the circle is a value of the lifted path, up to turns. -/
theorem cv_of_mem (hA : AllGen r.W) {s : ℝ≥0} {φ : ℝ} (h : cis (r.W 0 + 2 * π * φ) ∈ r.trace s) : ∃ v ≤ s, ∃ n : ℤ, cv r v = ((φ + n : ℝ) : ℂ) := by
  obtain ⟨v, hv, hve⟩ := h
  have hve : radialTip r.W v = cis (r.W 0 + 2 * π * φ) := hve
  rw [← radialCoverTip_exp hA.cont (hA.gen0 v), N23_1Fin.cis_eq_exp, tip_cv] at hve
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq hve
  have h2p : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨v, hv.2, n, ?_⟩
  push_cast at hn ⊢
  exact mul_left_cancel₀ h2p (by linear_combination hn)

/-- **The arc between a free point `e` and the least value `y` is free.** -/
theorem arc_all (hA : AllGen r.W) {y : ℝ} (hmin : ∀ (t : ℝ≥0) (y' : ℝ), cv r t = y' → y ≤ y') {s : ℝ≥0} {e : ℝ} (he : e ∈ Ioo (-1 : ℝ) 0) (hf : Free r s e) :
    ∀ φ ∈ Ico e y, Free r s φ := by
  have hoff : ∀ φ ∈ Ico e y, cis (r.W 0 + 2 * π * φ) ∉ r.trace s := by
    intro φ hφ hm
    obtain ⟨v, hv, n, h1⟩ := cv_of_mem hA hm
    have h2 := window hA he hf hv h1
    have h3 := hmin v _ h1
    have a1 : (n : ℝ) < 1 := by linarith [h2.2, hφ.1]
    have a2 : (0 : ℝ) < n := by linarith [hφ.2]
    have a1' : n < 1 := by exact_mod_cast a1
    have a2' : 0 < n := by exact_mod_cast a2
    omega
  exact fun φ hφ => arc hA hf (fun ψ hψ => hoff ψ ⟨hψ.1, hψ.2.trans_lt hφ.2⟩) φ ⟨hφ.1, le_rfl⟩

/-- **While the path is at its least real value some point of the circle is free.** -/
theorem free_least (hN : Nic r) (hC : Cut r) {σ : ℝ≥0} {y : ℝ} (hy : y < 0) (hσ : cv r σ = y) (hmin : ∀ (t : ℝ≥0) (y' : ℝ), cv r t = y' → y ≤ y') :
    ∃ φ : ℝ, Free r σ φ := by
  have hp := Real.pi_pos
  have h := Rg.of hN
  have hA := h.gen
  have hy1 : -1 < y := hN.low σ y hσ
  by_contra! hno
  -- the first time without a free point
  let N : Set ℝ≥0 := {s | ∀ φ : ℝ, ¬ Free r s φ}
  set T := sInf N with hT
  have hTσ : T ≤ σ := csInf_le (OrderBot.bddBelow _) hno
  have hTN : ∀ φ : ℝ, ¬ Free r T φ := fun φ hφ => by
    obtain ⟨t', ht', h1⟩ := free_later hA hφ
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (show N.Nonempty from ⟨σ, hno⟩) ht'
    exact hs φ (free_anti hst.le h1)
  have hTs : ∀ s < T, ∃ e ∈ Ioo (-1 : ℝ) 0, Free r s e := fun s hs => by
    have h1 : s ∉ N := fun h1 => absurd (csInf_le (OrderBot.bddBelow _) h1) (not_le.2 hs)
    obtain ⟨φ, hφ⟩ : ∃ φ : ℝ, Free r s φ := by by_contra! h2; exact h1 h2
    exact free_lap hA hφ
  have hT0 : 0 < T := pos_iff_ne_zero.2 fun h0 => hTN _ (by rw [h0]; exact free_start hA)
  -- the point at `y` was visited, only at the value `y`
  have hcl : cis (r.W 0 + 2 * π * y) ∈ closure (r.dom T) := by
    have h1 : cis (r.W 0 + 2 * π * y) = radialTip r.W σ := by
      rw [← radialCoverTip_exp hA.cont (hA.gen0 σ), tip_cv, hσ, N23_1Fin.cis_eq_exp]; push_cast; rfl
    rw [h1]
    exact closure_mono (N20_2.radialDomain_anti hTσ) (N20_2.radialTip_mem_closure (hA.gen0 σ))
  obtain ⟨t₀, ht₀, ht₀y⟩ : ∃ t₀ ≤ T, cv r t₀ = y := by
    obtain ⟨v, hv, n, h1⟩ := cv_of_mem hA (φ := y) (s := T) (by by_contra h1; exact hTN y ⟨hcl, h1⟩)
    have h2 := hN.apart σ v y n hy hσ (by rw [h1]; push_cast; rfl)
    exact ⟨v, hv, by rw [h1, h2]; simp⟩
  -- an access of `y` above the mark, and free arcs before `T`
  obtain ⟨a, ha1, ha2, hav, hfr⟩ : ∃ a : ℝ, r.W T - 2 * π + r.oneGap T < a ∧ a ≤ r.W T ∧ radialCoverInv r.W T a = ((r.W 0 + 2 * π * y : ℝ) : ℂ) ∧
      ∀ s₀ < T, ∃ s, s₀ < s ∧ s < T ∧ ∃ e, -1 < e ∧ e < y ∧ ∀ φ ∈ Ico e y, Free r s φ := by
    by_cases hbef : ∃ t₁ < T, cv r t₁ = y
    · obtain ⟨t₁, ht₁, ht₁y⟩ := hbef
      have hfs : ∀ s, t₁ ≤ s → s < T → ∃ e, -1 < e ∧ e < y ∧ ∀ φ ∈ Ico e y, Free r s φ := fun s h1 h2 => by
        obtain ⟨e, he, hef⟩ := hTs s h2
        exact ⟨e, he.1, (window hA he hef h1 ht₁y).1, arc_all hA hmin he hef⟩
      obtain ⟨a, ha⟩ := N28_2P10.exists_access hA hcl
      have hT' : (0 : ℝ) < T := NNReal.coe_pos.2 hT0
      have hroot : cis (r.W 0 + 2 * π * y) ≠ cis (r.W 0) := fun e' => by
        rw [N23_1Fin.cis_eq_exp, N23_1Fin.cis_eq_exp] at e'
        obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq e'
        have h1 : r.W 0 + 2 * π * y = r.W 0 + 2 * π * n := by exact_mod_cast hn
        have h2 : y = n := by nlinarith
        rw [h2] at hy hy1
        have h4 : n < 0 := by exact_mod_cast hy
        have h5 : -1 < n := by exact_mod_cast hy1
        omega
      have hbd : ∀ s : ℝ≥0, t₁ < s → s < T → (coverStep r.W s T a).re ∈ Icc (r.W s - 2 * π + r.oneGap s) (r.W s) := fun s h1 h2 => by
        obtain ⟨e, he, hey, hf⟩ := hfs s h1.le h2
        obtain ⟨L, hL1, hL2, hLv, -⟩ := edge h he hey hy.le hf
        rw [uniq hA hroot (hC _ e y he hey hy (hf e ⟨le_rfl, hey⟩)) (back_real hA ha h2.le).2 hLv]
        exact ⟨hL1.le, hL2⟩
      have hlim : a ∈ Icc (r.W T - 2 * π + r.oneGap T) (r.W T) := by
        have hWc := cont_real hA.cont
        have hXc := cont_real h.force.cont
        have hbc : ContinuousWithinAt (fun u : ℝ => (coverStep r.W u.toNNReal T (a : ℂ)).re) (Ioo (t₁ : ℝ) T) T :=
          (continuousOn_backre hA T a (a := 0) (b := T) le_rfl T ⟨hT'.le, le_rfl⟩).mono fun u hu => ⟨t₁.2.trans hu.1.le, hu.2.le⟩
        have e1 : (coverStep r.W (T : ℝ).toNNReal T (a : ℂ)).re = a := by rw [Real.toNNReal_coe, step_self hA, Complex.ofReal_re]
        have hlt : (t₁ : ℝ) < T := NNReal.coe_lt_coe.2 ht₁
        have hne : (𝓝[Ioo (t₁ : ℝ) T] (T : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot hlt
        have hb : ∀ u ∈ Ioo (t₁ : ℝ) T, (coverStep r.W u.toNNReal T (a : ℂ)).re ∈ Icc (r.W u.toNNReal - 2 * π + r.oneGap u.toNNReal) (r.W u.toNNReal) := fun u hu =>
          hbd _ (Real.lt_toNNReal_iff_coe_lt.2 hu.1) ((Real.toNNReal_lt_iff_lt_coe (t₁.2.trans hu.1.le)).2 hu.2)
        have hbc' : Tendsto (fun u : ℝ => (coverStep r.W u.toNNReal T (a : ℂ)).re) (𝓝[Ioo (t₁ : ℝ) T] (T : ℝ)) (𝓝 a) := by
          have := hbc.tendsto; rwa [e1] at this
        have hWt : Tendsto (fun u : ℝ => r.W u.toNNReal) (𝓝[Ioo (t₁ : ℝ) T] (T : ℝ)) (𝓝 (r.W T)) := by
          have := (hWc.continuousWithinAt (s := Ioo (t₁ : ℝ) T) (x := T)).tendsto; rwa [Real.toNNReal_coe] at this
        have hXt : Tendsto (fun u : ℝ => r.oneGap u.toNNReal) (𝓝[Ioo (t₁ : ℝ) T] (T : ℝ)) (𝓝 (r.oneGap T)) := by
          have := (hXc.continuousWithinAt (s := Ioo (t₁ : ℝ) T) (x := T)).tendsto; rwa [Real.toNNReal_coe] at this
        exact ⟨le_of_tendsto_of_tendsto ((hWt.sub_const _).add hXt) hbc' (eventually_mem_nhdsWithin.mono fun u hu => (hb u hu).1),
          le_of_tendsto_of_tendsto hbc' hWt (eventually_mem_nhdsWithin.mono fun u hu => (hb u hu).2)⟩
      refine ⟨a, lt_of_le_of_ne hlim.1 fun e1 => ?_, hlim.2, ha, fun s₀ hs₀ => ?_⟩
      · -- the mark has a visited value
        have h2 : radialCoverInv r.W T ((r.W T + r.oneGap T : ℝ) : ℂ) ∈ radialCoverTip r.W '' Icc 0 T := by
          rcases (h.force.mem T).1.eq_or_lt with h0 | h0
          · rw [← h0, add_zero]; exact ⟨T, ⟨bot_le, le_rfl⟩, rfl⟩
          · have h1 : r.W T + r.oneGap T ∈ closure (Ioo (r.W T) (r.W T + r.oneGap T)) := by
              rw [closure_Ioo (by linarith)]; exact ⟨by linarith, le_rfl⟩
            rw [← (Flk.past_closed hN).closure_eq]
            refine map_mem_closure (f := fun x : ℝ => radialCoverInv r.W T x) (line_cont hA T) h1 fun x hx => ?_
            rcases N64_7Fin.label_left hA h.force hx.1 hx.2 with ⟨u, hu, e2⟩ | ⟨x', x1, x2, -⟩
            · exact ⟨u, ⟨bot_le, hu⟩, e2.symm⟩
            · rw [h.zero] at x2; linarith
        obtain ⟨u, -, hu⟩ := h2
        have h3 := deck hA T a 1
        rw [show a + 2 * π * ((1 : ℤ) : ℝ) = r.W T + r.oneGap T by rw [← e1]; push_cast; ring, ← hu, ha] at h3
        have h4 : cv r u = y + ((1 : ℤ) : ℂ) := by
          have h2p : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
          rw [tip_cv] at h3
          push_cast at h3 ⊢
          exact mul_left_cancel₀ h2p (by linear_combination h3)
        exact one_ne_zero (hN.apart σ u y 1 hy hσ h4)
      · obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hs₀ ht₁)
        exact ⟨s, (le_max_left _ _).trans_lt hs1, hs2, hfs s ((le_max_right _ _).trans hs1.le) hs2⟩
    · push Not at hbef
      have hTy : cv r T = y := by
        rcases ht₀.eq_or_lt with e | e
        · rw [← e]; exact ht₀y
        · exact absurd ht₀y (hbef t₀ e)
      have hNew : New r T y := ⟨hy, hTy, fun t' ht' y' h1 => lt_of_le_of_ne (hmin t' y' h1) fun e => hbef t' ht' (by rw [h1, e])⟩
      refine ⟨r.W T, ?_, le_rfl, ?_, fun s₀ hs₀ => ?_⟩
      · linarith [lt_of_le_of_ne (h.force.mem T).2 (gap_ne_two hN hNew)]
      · show radialCoverTip r.W T = _
        rw [tip_cv, hTy]; push_cast; rfl
      · obtain ⟨s, hs1, hs2⟩ := exists_between hs₀
        obtain ⟨ε, hε, h1⟩ := free_near hN hNew hs2
        refine ⟨s, hs1, hs2, max (y - ε / 2) ((y - 1) / 2), lt_max_of_lt_right (by linarith), max_lt (by linarith) (by linarith), fun φ hφ => h1 φ ?_⟩
        rw [abs_lt]; constructor <;> linarith [hφ.2, (le_max_left (y - ε / 2) ((y - 1) / 2)).trans hφ.1]
  -- the contradiction between the mark and the access
  obtain ⟨z, hz1, hz2⟩ := exists_between ha1
  obtain ⟨b, hb, hby⟩ := below h hC hy hT0 ha2 hav hfr hz1 hz2
  have hd := deck hA T z 1
  rw [show z + 2 * π * ((1 : ℤ) : ℝ) = z + 2 * π by simp, hb] at hd
  rcases label_char hA h.force (t := T) (y := z + 2 * π) (by linarith) (by linarith) with ⟨u, -, e1⟩ | ⟨θ, hθ, e1⟩
  · have h1 : radialCoverTip r.W u = b := by rw [hd] at e1; push_cast at e1; linear_combination -e1
    have h2 := hmin u _ (cv_real h1)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  · refine hTN ((b - r.W 0) / (2 * π)) (free_of_char hA hθ ?_)
    have h1 : θ 0 = b + 2 * π * ((1 : ℤ) : ℝ) := by rw [hd] at e1; exact_mod_cast e1.symm
    rw [h1, cis_turn]; congr 1; field_simp; ring

/-- **The least real value of one path is taken once.** -/
theorem once (hN : Nic r) (hC : Cut r)
    (hB : ∀ (t u σ : ℝ≥0) (y : ℝ), t ≤ u → u < σ → cv r t = y → cv r σ = y → (∀ s ≤ σ, ∀ y' : ℝ, cv r s = y' → y ≤ y') → (∀ s ∈ Ico u σ, cv r s ≠ y) → Lft (shiftW r.W σ))
    {t : ℝ≥0} {y : ℝ} (hy : y < 0) (ht : cv r t = y)
    (hmin : ∀ (t' : ℝ≥0) (y' : ℝ), cv r t' = y' → y ≤ y') : ∀ t' > t, cv r t' ≠ y := by
  intro t' htt' ht'
  have hp := Real.pi_pos
  have h := Rg.of hN
  have hA := h.gen
  have hcv : Continuous (cv r) := ((continuous_coverTip hA).sub continuous_const).div_const _
  -- a return after a time off `y`
  obtain ⟨u, hu, huy⟩ := moves hA htt' y ht
  have hcl : IsClosed {s | u ≤ s ∧ cv r s = y} := isClosed_Ici.inter (isClosed_eq hcv continuous_const)
  obtain ⟨σ, ⟨huσ, hσy⟩, hσm⟩ : ∃ σ, σ ∈ {s | u ≤ s ∧ cv r s = y} ∧ ∀ s ∈ {s | u ≤ s ∧ cv r s = y}, σ ≤ s :=
    ⟨_, hcl.csInf_mem ⟨t', hu.2.le, ht'⟩ (OrderBot.bddBelow _), fun s hs => csInf_le (OrderBot.bddBelow _) hs⟩
  have huσ' : u < σ := lt_of_le_of_ne huσ fun e => huy (by rw [e]; exact hσy)
  have hσ0 : 0 < σ := bot_le.trans_lt huσ'
  have hLft := hB t u σ y hu.1.le huσ' ht hσy (fun s _ => hmin s) fun s hs e => absurd (hσm s ⟨hs.1, e⟩) (not_le.2 hs.2)
  -- a free arc at the return
  obtain ⟨φ₀, hφ₀⟩ := free_least hN hC hy hσy hmin
  obtain ⟨e, he, hef⟩ := free_lap hA hφ₀
  have hey : e < y := (window hA he hef le_rfl hσy).1
  have hfree := arc_all hA hmin he hef
  set Y : ℂ := ((r.W 0 + 2 * π * y : ℝ) : ℂ) with hYd
  have htipσ : radialCoverTip r.W σ = Y := by rw [tip_cv, hσy, hYd]; push_cast; rfl
  have hbel : ∀ z, r.W σ - 2 * π + r.oneGap σ < z → z < r.W σ → ∃ b : ℝ, radialCoverInv r.W σ z = b ∧ b < r.W 0 + 2 * π * y := fun z h1 h2 =>
    below h hC hy hσ0 le_rfl htipσ (fun s₀ hs₀ => by
      obtain ⟨s, hs1, hs2⟩ := exists_between hs₀
      exact ⟨s, hs1, hs2, e, he.1, hey, fun φ hφ => free_anti hs2.le (hfree φ hφ)⟩) h1 h2
  -- the visit to the left of the driver
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.1 (continuous_coverTip hA) σ π hp
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.1 (line_cont hA σ) (r.W σ) π hp
  have hgap : r.oneGap σ < 2 * π := by
    obtain ⟨x, h3, h4, -⟩ := acc h he hef
    linarith
  obtain ⟨s, hs0, hsδ, x, hx, hsx⟩ := hLft (min (min δ₁ δ₂) (2 * π - r.oneGap σ)) (lt_min (lt_min hδ₁ hδ₂) (by linarith))
  have hsδ₁ : (s : ℝ) < δ₁ := hsδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hxδ₂ : -δ₂ < x := by linarith [hx.1, (min_le_left (min δ₁ δ₂) (2 * π - r.oneGap σ)).trans (min_le_right _ _)]
  have hxg : r.oneGap σ - 2 * π < x := by linarith [hx.1, min_le_right (min δ₁ δ₂) (2 * π - r.oneGap σ)]
  obtain ⟨b, hb, hby⟩ := hbel (r.W σ + x) (by linarith) (by linarith [hx.2])
  have h3 : radialTip r.W (σ + s) = Complex.exp (Complex.I * b) := by
    rw [RadSew.radialTip_add hA.cont (hA.gen0 σ).1 (hA.gen σ s).1, hsx, show shiftW r.W σ 0 = r.W σ by simp [RadSew.shiftW], ← hb,
      (radialCoverInv_spec hA.cont (hA.gen0 σ)).2.2.2.2.2.1 _ (by simp), N23_1Fin.cis_eq_exp]
  rw [← radialCoverTip_exp hA.cont (hA.gen0 (σ + s))] at h3
  obtain ⟨n, hn⟩ := deck_eq_of_cover_exp_eq h3
  have h4 := h1 (σ + s) (by rw [NNReal.dist_eq]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg s.coe_nonneg]; exact hsδ₁)
  have h5 := h2 (r.W σ + x) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_neg hx.2]; linarith)
  have h6 : radialCoverInv r.W σ (r.W σ) = Y := htipσ
  rw [htipσ, hn] at h4
  rw [show radialCoverInv r.W σ ((r.W σ + x : ℝ) : ℂ) = b from hb, h6] at h5
  have hn0 : n = 0 := by
    rw [hYd, dist_eq_norm, show (b : ℂ) + 2 * π * n - ((r.W 0 + 2 * π * y : ℝ) : ℂ) = ((b + 2 * π * n - (r.W 0 + 2 * π * y) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_lt] at h4
    rw [hYd, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h5
    have a1 : (n : ℝ) < 1 := by by_contra! hc; nlinarith [h4.2, h5.1]
    have a2 : (-1 : ℝ) < n := by by_contra! hc; nlinarith [h4.1, h5.2]
    have a1' : n < 1 := by exact_mod_cast a1
    have a2' : -1 < n := by exact_mod_cast a2
    omega
  rw [hn0] at hn
  have h9 := hmin _ _ (cv_real (u := σ + s) (b := b) (by rw [hn]; simp))
  rw [le_div_iff₀ (by positivity)] at h9
  linarith

/-- **`OnceStep` from its parts.** `hN`: the regularity of the path, which `Flk.nic_ae` gives from the band from the root. -/
theorem onceStep_of (h42 : N72_2Fin.Open42_2L) (hN : ∀ K c μ : ℝ, 4 < K → crit K < c → c < avoid K → ∀ᵐ r ∂radial K μ (.one 0 0 c), Nic r) (s1 : CutStep)
    (s2 : LeftStep) : OnceStep := by
  intro K c μ hK h1 h2
  filter_upwards [hN K c μ hK h1 h2, s1 h42 K c μ hK h1 h2, s2 K c μ hK h1 h2] with r a1 a2 a3 t y hy ht hmin
  exact once a1 a2 a3 hy ht hmin

end IGBlueprint.Lib.N72_7Fin.Flo
