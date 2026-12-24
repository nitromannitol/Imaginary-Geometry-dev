import IGBlueprint.Lib.N11_4SdmShf
import IGBlueprint.Lib.N11_4SglTip
import IGBlueprint.Lib.N11_4SglOne
import IGBlueprint.Lib.N11_4ShkStg
import IGBlueprint.Lib.N62_4SimpleCapacity
import IGBlueprint.Lib.N4_6FutureMap

/-! # Node 11.4, the middle of a walk, `MarkStep`: a stroke of the pass is the path of a fine stage

`any_word`: the path of a stage which fits is the path of a fine stage of any ordered word (the marks are moved by the flow and stay after the end; the
construction is that of `N11_4Sdm.any_fine`). `rest_path`: so is, in the chart after a cut, the rest after the cut. -/

set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shl
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N7_3Fin
open InteractingSLE
open InteractingSLE.MartChar.RealFlow (rightImg rightImg_zero continuousOn_rightImg)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.StrongMarkov IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.N4_6PrefixGeom

variable {t : Side} {w v : Word} {a : Stage}

theorem inj_path (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0) (hp : 0 < a.life) (hs : a.path.Simple) :
    InjOn a.η {u : ℝ≥0 | (u : ℝ≥0∞) < a.life} := by
  have hL := clock_raw_pos_alive hg hW h0 hp
  have key : ∀ u v : ℝ≥0, (v : ℝ≥0∞) < a.life → u < v → a.η u ≠ a.η v := by
    intro u v hv huv he
    have hcl : cl a u = cl a v := hs (cl_mem a u) (cl_mem a v) ((run_cl_eq hg hL u).trans ((congrArg pt he).trans (run_cl_eq hg hL v).symm))
    refine N15_1.eta_grows hg.1 hW h0 huv hv ?_
    rintro _ ⟨z, hz, rfl⟩
    have hcl' : cl a z = cl a u := le_antisymm ((cl_mono a hz.2).trans_eq hcl.symm) (cl_mono a hz.1)
    exact Or.inl ⟨u, ⟨bot_le, le_rfl⟩, OnePoint.coe_injective ((run_cl_eq hg hL u).symm.trans
      ((congrArg a.path.run hcl'.symm).trans (run_cl_eq hg hL z)))⟩
  intro u hu v hv he
  rcases lt_trichotomy u v with h | h | h
  · exact absurd he (key u v hv h)
  · exact h
  · exact absurd he.symm (key v u hu h)

/-- **The path of a stage which fits is the path of a fine stage of any word.** -/
theorem any_word (hF : Fit t w a) (hp : 0 < a.life) (hv : v.ordered) : ∃ b : Stage, Fine v b ∧ b.W = a.W ∧ b.η = a.η ∧ b.life = a.life := by
  have hW : Continuous a.toDrive.realDriver := hF.cont.comp continuous_real_toNNReal
  have h0 : a.toDrive.realDriver 0 = 0 := by show a.W (0 : ℝ).toNNReal = 0; rw [Real.toNNReal_zero]; exact hF.zero
  have fz : ∀ u : ℝ≥0, a.life ≤ u → a.W u = a.W a.life.toNNReal := fun u hu => by
    have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hu
    exact (hF.dies (lt_top_iff_ne_top.2 hl)).frozen u (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact hu)
  set L : ℝ≥0 → ℝ≥0 := fun u => if a.life = ⊤ then u else min u a.life.toNNReal with hL
  have hLc : Continuous L := by
    by_cases hl : a.life = ⊤
    · simp only [hL, ite_eq_left hl]; exact continuous_id
    · simp only [hL, ite_eq_right hl]; exact continuous_id.min continuous_const
  have hLt : ∀ {u : ℝ≥0}, (u : ℝ≥0∞) ≤ a.life → L u = u := fun {u} hu => by
    by_cases hl : a.life = ⊤
    · simp only [hL, ite_eq_left hl]
    · simp only [hL, ite_eq_right hl]
      exact min_eq_left (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact hu)
  set iR : ℝ → ℝ≥0 → ℝ := fun x u => rightImg a.toDrive.realDriver x u
  set iL : ℝ → ℝ≥0 → ℝ := fun x u => -rightImg (fun s => -a.toDrive.realDriver s) (-x) u
  have cR : ∀ x, Continuous (iR x) := fun x => (continuousOn_rightImg hW x).comp_continuous NNReal.continuous_coe fun s => s.coe_nonneg
  have cL : ∀ x, Continuous (iL x) := fun x => ((continuousOn_rightImg hW.neg (-x)).comp_continuous NNReal.continuous_coe fun s => s.coe_nonneg).neg
  let V : Side → ℕ → ℝ≥0 → ℝ := fun s i u => match s with
    | .left => if hi : i < v.left.length then iL (v.xL ⟨i, hi⟩) (L u) else 0
    | .right => if hi : i < v.right.length then iR (v.xR ⟨i, hi⟩) (L u) else 0
  let d : Drive := ⟨a.W, V, a.life⟩
  have hd : ∀ s i, Continuous (V s i) := fun s i => by
    cases s with
    | left => by_cases hi : i < v.left.length
              · simpa only [V, dite_eq_left hi, Function.comp_def] using (cL (v.xL ⟨i, hi⟩)).comp hLc
              · simpa only [V, dite_eq_right hi] using continuous_const
    | right => by_cases hi : i < v.right.length
               · simpa only [V, dite_eq_left hi, Function.comp_def] using (cR (v.xR ⟨i, hi⟩)).comp hLc
               · simpa only [V, dite_eq_right hi] using continuous_const
  have eL : ∀ (i : Fin v.left.length) (u : ℝ≥0), V .left i u = iL (v.xL i) (L u) := fun i u => dite_eq_left i.2
  have eR : ∀ (i : Fin v.right.length) (u : ℝ≥0), V .right i u = iR (v.xR i) (L u) := fun i u => dite_eq_left i.2
  have hstop : ∀ u : ℝ≥0, Continuous (d.stopW u) ∧ d.stopW u 0 = 0 := fun u =>
    ⟨hF.cont.comp (continuous_const.min continuous_id), by simpa [Drive.stopW, d] using hF.zero⟩
  have hag : ∀ {u r : ℝ≥0}, r ≤ u → EqOn (fun s : ℝ => d.stopW u s.toNNReal) a.toDrive.realDriver (Icc 0 (r : ℝ)) := fun {u r} hr s hs => by
    show a.W (min u s.toNNReal) = a.W s.toNNReal
    rw [min_eq_right ((Real.toNNReal_le_iff_le_coe.2 hs.2).trans hr)]
  have T : N4_1Parts.Traced v ⟨d, a.η⟩ := by
    refine ⟨⟨hF.cont, hd, fun s i hi => ?_, fun u hu => ⟨fz u hu, fun s i => ?_⟩⟩, hF.gen, hF.zero,
      fun i => ?_, fun j => ?_, fun u hu => ⟨fun i => ?_, fun j => ?_⟩⟩
    · funext u
      cases s with
      | left => exact dite_eq_right (not_lt.2 hi)
      | right => exact dite_eq_right (not_lt.2 hi)
    · have hl : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hu
      have e : L u = L a.life.toNNReal := by
        simp only [hL, ite_eq_right hl]
        rw [min_self, min_eq_right (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hl]; exact hu)]
      show V s i u = V s i a.life.toNNReal
      cases s with
      | left => simp only [V, e]
      | right => simp only [V, e]
    · show V .left i 0 = _
      rw [eL, hLt (by simp)]
      show -rightImg _ _ ((0 : ℝ≥0) : ℝ) = _
      have h1 := rightImg_zero (w := fun s => -a.toDrive.realDriver s) hW.neg (by simp [h0]) (neg_nonneg.2 (hv.2.1 i))
      rw [NNReal.coe_zero, h1, neg_neg]
    · show V .right j 0 = _
      rw [eR, hLt (by simp)]
      show rightImg _ _ ((0 : ℝ≥0) : ℝ) = _
      rw [NNReal.coe_zero, rightImg_zero hW h0 (hv.2.2.2 j)]
    · obtain ⟨x, hx, -⟩ := InteractingSLE.Certify2426.existsUnique_isLeftForceImage (hstop u).1 (hstop u).2 (hv.2.1 i)
      refine ⟨x, hx, fun r hr => ?_⟩
      show V .left i r = _
      rw [(InteractingSLE.Certify2426.isLeftForceImage_iff.1 hx).2.2.2, eL, hLt ((ENNReal.coe_le_coe.2 hr.2).trans hu.le)]
      exact congrArg Neg.neg (Sec7.Lemma71B.rightImg_congr hW.neg r.coe_nonneg (fun s hs => congrArg Neg.neg (hag hr.2 hs)) _).symm
    · obtain ⟨x, hx, -⟩ := InteractingSLE.Certify2426.existsUnique_isRightForceImage (hstop u).1 (hstop u).2 (hv.2.2.2 j)
      refine ⟨x, hx, fun r hr => ?_⟩
      show V .right j r = _
      rw [(InteractingSLE.Certify2426.isRightForceImage_iff.1 hx).2.2.2, eR, hLt ((ENNReal.coe_le_coe.2 hr.2).trans hu.le)]
      exact (Sec7.Lemma71B.rightImg_congr hW r.coe_nonneg (hag hr.2) _).symm
  refine ⟨⟨d, a.η⟩, ⟨T, ⟨N4_6Gen.mem_gen_of_regular ⟨T.frozen, T.generated, T.zero, T.left, T.right⟩, hp⟩, ?_⟩, rfl, rfl, rfl⟩
  exact N11_4Sdm.simple_of (b := ⟨d, a.η⟩) hF.gen hF.cont hF.zero (inj_path hF.gen hF.cont hF.zero hp hF.simple)

theorem path_congr {b : Stage} (h1 : b.η = a.η) (h2 : b.life = a.life) (u : ℝ≥0) : b.path = a.path ∧ b.segment u = a.segment u ∧ b.future u = a.future u := by
  obtain ⟨⟨W, V, l⟩, η⟩ := a
  obtain ⟨⟨W', V', l'⟩, η'⟩ := b
  obtain rfl : η' = η := h1
  obtain rfl : l' = l := h2
  exact ⟨rfl, rfl, rfl⟩

/-- **The rest after a cut** is the picture of the path of a fine stage of the word after the cut. -/
theorem rest_path (hF : Fit t w a) (hv : v.ordered) {τ : ℝ≥0} (h0 : 0 < τ) (hl : (τ : ℝ≥0∞) < a.life) :
    ∃ e : Stage, Fine (segWord v (a.segment τ)) e ∧ a.path.after (a.segment τ) = e.path.map (segChart (a.segment τ)) := by
  obtain ⟨b, hb, eW, eη, el⟩ := any_word hF ((ENNReal.coe_pos.2 h0).trans hl) hv
  have hlb : (τ : ℝ≥0∞) < b.life := el ▸ hl
  obtain ⟨e1, e2, e3⟩ := path_congr eη el τ
  obtain ⟨c, hc, -, -, hZ, hs, hr⟩ := N11_4Sdm.exists_long hb h0 hlb.le
  have R := N11_4Sdm.later_rst (w := v) hb (N11_4Sdm.future_gen hb h0 hlb) h0 hlb
  have hL := N11_4Sdm.later_fine hb hv h0 hlb
  refine ⟨N62_8Fin.later b v τ, ?_, ?_⟩
  · rw [← e2, ← hs, ← reword_eq_segWord v hc.good (N11_3Fin.wordM_of_fine hc) h0, hr]; exact hL
  · have e4 : b.future τ = _ := N4_6FutureMap.future_eq_map R.ga R.gb R.Wa R.Wb R.a0 R.b0 R.pos R.lt R.life R.shift
    refine (e3.symm.trans e4).trans (N17_2Chart.map_congr (N4_1.trace_path_subset R.gb) fun q hq => ?_)
    rw [← hZ, ← e2, ← hs]
    exact (segChart_spec hc.good h0 hq).symm

end IGBlueprint.Lib.N11_4Shl
