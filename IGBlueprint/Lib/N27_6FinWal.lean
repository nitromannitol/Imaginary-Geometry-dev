import IGBlueprint.Lib.N27_6FinDom
import IGBlueprint.Lib.N27_6FinIdx
import IGBlueprint.Lib.N27_6FinTip
import IGBlueprint.Lib.N27_6FinBdv
import IGBlueprint.Lib.N27_6FinCmp
import IGBlueprint.Lib.N27_6FinChr
import IGBlueprint.Lib.N27_1FinComp
import IGBlueprint.Lib.N27_5FinHRVal

/-!
# Node 27.6: the corridor to the wall, its chart in the collar and the limits at both ends

`CorW.wall`: the corridor gives the chart `rW` into the collar, flat over the wall. `CorW.fits`: it satisfies the geometric
hypotheses of the corridor comparison. `CorW.rW_lim`: its limits at the
wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N27_3Fin (Tip)
open IGBlueprint.Lib.N27_1Fin hiding argOf_diff argOf_arg argOf_im Wall
open IGBlueprint.Lib.N27_5Fin (tmG)

/-! ### The inverse of the collar map -/

theorem winv_mem {W : WallCollar} {w : ℂ} (hw : w ∈ W.f '' halfDisk W.r) :
    W.inv w ∈ halfDisk W.r ∧ W.f (W.inv w) = w := by
  obtain ⟨z, hz, he⟩ := hw
  exact Classical.epsilon_spec (p := fun z => z ∈ halfDisk W.r ∧ W.f z = w) ⟨z, hz, he⟩

theorem winv_f {W : WallCollar} (hi : InjOn W.f (halfDisk W.r)) {z : ℂ} (hz : z ∈ halfDisk W.r) : W.inv (W.f z) = z := by
  obtain ⟨h1, h2⟩ := winv_mem (mem_image_of_mem W.f hz)
  exact hi h1 hz h2

theorem isOpen_halfDisk (r : ℝ) : IsOpen (halfDisk r) := N27_1Fin.isOpen_H.inter isOpen_ball

theorem winv_diff {W : WallCollar} {U : Window} (hW : bankChart (points U) W.r W.f) :
    DifferentiableOn ℂ W.inv (W.f '' halfDisk W.r) :=
  SmallGammaGeodesics.CC.differentiableOn_leftInv (isOpen_halfDisk _) hW.2.1 hW.2.2.1 fun _ hz => winv_f hW.2.2.1 hz

/-! ### The limits of the corridor map at the tip -/

section TipEnd

variable {K : Set ℂ} {o : Opening} {G k₀ : ℂ → ℂ} {δ : ℝ}

/-- The corridor map at the tip. -/
theorem tip_tendsto (C : Tip K o G k₀ δ) {x : ℝ} (hx : x ∈ Ioo (-δ) δ) :
    ∃ w ∈ K, Tendsto (fun u => phys K o (G u)) (𝓝[H] (x : ℂ)) (𝓝 w) := by
  have hz := C.hz
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) δ := C.chart.real_mem hx
  have hxS : (x : ℂ) ∈ S0 δ := Or.inr hxb
  set y := (hat G k₀ x).re with hy
  have hyx : hat G k₀ x = (y : ℂ) := C.chart.hat_real hx
  have hn : ‖o.f y‖ = 1 := N24_1Fin.norm_f_real hz y
  refine ⟨F K (o.f y), C.hull.F_circle hn, ?_⟩
  have h1 : Tendsto (hat G k₀) (𝓝 (x : ℂ)) (𝓝 (y : ℂ)) := by
    have := (C.chart.analyticAt (C.dom hxS)).continuousAt.tendsto
    rwa [hyx] at this
  have hd : (y : ℂ) - star o.z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; exact hz.ne' this
  have hfc : ContinuousAt o.f (y : ℂ) := by
    unfold Opening.f
    exact ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) hd)
  have h2 : Tendsto (fun u => o.f (G u)) (𝓝[H] (x : ℂ)) (𝓝[closedBall 0 1 \ {0}] (o.f y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine ((hfc.tendsto.comp h1).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      show o.f (hat G k₀ u) = _
      rw [hat_up hu]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have := mem_punc.1 (C.punc_mem hu)
      exact ⟨mem_closedBall_zero_iff.2 this.1.le, this.2⟩
  have h3 := C.hull.F_cont (o.f y) ⟨mem_closedBall_zero_iff.2 hn.le, fun h => by
    rw [mem_singleton_iff] at h; rw [h, norm_zero] at hn; norm_num at hn⟩
  exact h3.tendsto.comp h2

end TipEnd

/-! ### The corridor -/

/-- The corridor in the collar. -/
def rW (K : Set ℂ) (o : Opening) (G : ℂ → ℂ) (W : WallCollar) (u : ℂ) : ℂ := W.inv (phys K o (G u))

variable {K : Set ℂ} {o : Opening} {W : WallCollar} {x : ℝ} {A : Set ℂ} {G k₀ Q : ℂ → ℂ} {δ : ℝ}

theorem mem_ball_one {t δ : ℝ} (ht : t ∈ Ioo (1 - δ) (1 + δ)) : (t : ℂ) ∈ ball (1 : ℂ) δ := by
  rw [mem_ball_iff_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **The chart of the corridor in the collar.** -/
theorem CorW.wall (C : CorW K o W x A G k₀ Q δ) {U : Window} (hW : bankChart (points U) W.r W.f) :
    Wall K o G W.f (halfDisk W.r) (rW K o G W) Q x δ := by
  have hm : ∀ u ∈ H, phys K o (G u) ∈ W.f '' halfDisk W.r := fun u hu => C.sub (C.bij.mapsTo hu)
  refine ⟨C.tip.chart.pos, fun u hu => winv_mem (hm u hu), (winv_diff hW).comp C.tip.phys_diff hm, C.flat1, C.Qs,
    fun u hu => ?_⟩
  have h1 : Q u ∈ halfDisk W.r := ⟨C.flat1.up u (by simpa using hu.2) hu.1, C.Qm hu.2⟩
  show W.inv _ = _
  have h2 : phys K o (G u) = W.f (Q u) := C.eq1 hu
  rw [h2, winv_f hW.2.2.1 h1]

/-- The collar coordinate near a real point next to `1`. -/
theorem CorW.rW_lim (C : CorW K o W x A G k₀ Q δ) {U : Window} (hW : bankChart (points U) W.r W.f) {t : ℝ}
    (ht : t ∈ Ioo (1 - δ) (1 + δ)) : ∃ y ∈ Ioo (-W.r) W.r, Q t = y ∧
      Tendsto (rW K o G W) (𝓝[H] (t : ℂ)) (𝓝[halfDisk W.r] (y : ℂ)) := by
  have htb := mem_ball_one ht
  have h1 : (Q t).im = 0 := C.flat1.real t (by simpa using htb) (Complex.ofReal_im t)
  have h2 : Q t = ((Q t).re : ℂ) := Complex.ext rfl h1
  have h3 : Q t ∈ ball (0 : ℂ) W.r := C.Qm htb
  refine ⟨(Q t).re, ?_, h2, ?_⟩
  · rw [h2, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h3
    exact abs_lt.1 h3
  · rw [← h2]
    have w := C.wall hW
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu => (w.mem u hu).1⟩
    have h4 : ContinuousAt Q (t : ℂ) := by
      have := C.flat1.diff.continuousOn
      rw [Complex.ofReal_one] at this
      exact this.continuousAt (isOpen_ball.mem_nhds htb)
    refine (h4.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds htb)] with u h5 h6
    exact (w.eq ⟨h5, h6⟩).symm

theorem CorW.leaves (C : CorW K o W x A G k₀ Q δ) {U : Window} (hW : bankChart (points U) W.r W.f) {t : ℝ}
    (ht : t ∈ Ioo (1 - δ) (1 + δ)) {L : Set ℂ} (hL : L ⊆ points U) (hLc : IsCompact L) :
    ∀ᶠ u in 𝓝[H] (t : ℂ), phys K o (G u) ∉ L := by
  obtain ⟨y, hy, -, h1⟩ := C.rW_lim hW ht
  filter_upwards [h1.eventually (hW.2.2.2.2 y hy L hL hLc), self_mem_nhdsWithin] with u h2 hu
  rwa [((C.wall hW).mem u hu).2] at h2

theorem CorW.maps (C : CorW K o W x A G k₀ Q δ) {U : Window} (hW : bankChart (points U) W.r W.f) :
    MapsTo (fun u => phys K o (G u)) H (points U \ K) := fun u hu =>
  ⟨by show phys K o (G u) ∈ _; rw [← ((C.wall hW).mem u hu).2]; exact hW.2.2.2.1 ((C.wall hW).mem u hu).1, Hull.ext_disjoint (C.tip.phys_ext hu)⟩

theorem CorW.leaves0 (C : CorW K o W x A G k₀ Q δ) {t : ℝ} (ht : t ∈ Ioo (-δ) δ) {S L : Set ℂ} (hL : L ⊆ S \ K)
    (hLc : IsCompact L) : ∀ᶠ u in 𝓝[H] (t : ℂ), phys K o (G u) ∉ L := by
  obtain ⟨w, hw, h1⟩ := tip_tendsto C.tip ht
  exact h1.eventually (hLc.isClosed.isOpen_compl.mem_nhds fun h => (hL h).2 hw)

/-- **The corridor fits.** -/
theorem CorW.fits (C : CorW K o W x A G k₀ Q δ) {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃) {U : Window}
    (hW : bankChart (points U) W.r W.f) (hadm : ZBAdmissible U) {r : ℝ} (hr : 0 < r) (hrδ : r < δ) {V : Window}
    (hV : points V = points U \ K) : (corW K o G 1 r (aC K ℓ₁ ℓ₂ ℓ₃)).fits V := by
  have hs : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hVU : V ≤ U := by
    show points V ⊆ points U
    rw [hV]; exact sdiff_subset
  have h1 := centre_mem hs hr
  have hHr : IsRegion H := ⟨N27_1Fin.isOpen_H, ⟨⟨_, h1.1.1⟩, N27_1Fin.convex_H.isPreconnected⟩⟩
  refine ⟨⟨?_, InteractingSLE.GFF.zbAdmissible_mono hVU hadm⟩, hHr, subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    C.tip.phys_diff, C.tip.phys_inj, ?_, C.tip.aC_lift L, fun y hy => ?_⟩
  · rw [hV]; exact ⟨_, C.maps hW h1.1.1⟩
  · show IsRegion (points (win (Rg 1 r)))
    rw [points_win_Rg]; exact ⟨isOpen_Rg 1 r, connected_Rg hs hr⟩
  · show IsCompact (closure (points (win (Rg 1 r))))
    rw [points_win_Rg]; exact (isBounded_Rg hs).isCompact_closure
  · exact inter_subset_right
  · show points (win (Rg 1 r)) ⊆ H
    rw [points_win_Rg]; exact Rg_sub
  · show (0 : ℝ) ≠ 1
    norm_num
  · exact mem_interior_iff_mem_nhds.2 (contacts_nhds hs hr K o G _).1
  · exact mem_interior_iff_mem_nhds.2 (contacts_nhds hs hr K o G _).2
  · show MapsTo (fun u => phys K o (G u)) H (points V)
    rw [hV]; exact C.maps hW
  · refine ⟨δ - r, by linarith, inter_subset_right, fun t ht M hM hMc => ?_⟩
    rw [hV] at hM
    rcases contacts_cases hs hr hy with h | h
    · exact C.leaves0 ⟨by linarith [ht.1, (abs_le.1 h).1], by linarith [ht.2, (abs_le.1 h).2]⟩ hM hMc
    · exact C.leaves hW ⟨by linarith [ht.1, (abs_le.1 h).1], by linarith [ht.2, (abs_le.1 h).2]⟩
        (hM.trans sdiff_subset) hMc

/-- The corridor map near a real point close to one of its ends, as a local chart. -/
theorem CorW.loc (C : CorW K o W x A G k₀ Q δ) {U : Window} (hW : bankChart (points U) W.r W.f) {t : ℝ}
    (ht : t ∈ Ioo (-δ) δ ∪ Ioo (1 - δ) (1 + δ)) :
    ∃ s > 0, Loc (points U \ K) (fun u => phys K o (G u)) t s := by
  obtain ⟨s, hs, h1⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.union isOpen_Ioo) t ht
  rw [Real.ball_eq_Ioo] at h1
  refine ⟨s, hs, hs, C.tip.phys_diff.mono inter_subset_left, C.tip.phys_inj.mono inter_subset_left,
    (C.maps hW).mono_left inter_subset_left, fun y hy L hL hLc => ?_⟩
  rcases h1 hy with h2 | h2
  · exact C.leaves0 h2 hL hLc
  · exact C.leaves hW h2 (hL.trans sdiff_subset) hLc

end IGBlueprint.Lib.N27_6Fin
