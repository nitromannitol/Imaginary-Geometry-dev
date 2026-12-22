import IGBlueprint.Lib.N30_1AttachedChart
import IGBlueprint.Lib.N15_3Access

/-! Node 27.1 (board draft, igc-c2), I-c(map) step T1: **cutting the slit window.**

The slit window `H \ K` around a compact prefix trace `K ⊆ H` is doubly connected, so it has no Riemann
map. We cut it along a straight segment from a point `q ≠ p` of `K` (`p` is the tip) down to the real
line. The segment `seg q d` runs from `q` with direction `d − i`, scaled by `Im q`, so it ends on `ℝ`.
It meets `K` only at `q`: take `q` leftmost with `d = −1` or rightmost with `d = 1`; if `K` lies in a
vertical line, take any `q ≠ p` with `d = 1` (`exists_cut`).

The cut set `K ∪ seg` is a compact, connected, locally connected set. With the closed lower half it
gives a locally connected continuum `F = halfᶜ ∪ pt '' (K ∪ seg)`. Every component of
`half \ pt '' (K ∪ seg) = Fᶜ` therefore has a Riemann map extending to the closed disc
(`exists_cut_chart`, via `SphereRiemann.exists_extended`, as in `N15_3Acc.soleAt_of`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace TipCut

/-- The cut segment from `q`: `s ↦ q + s·Im q·(d − i)`. -/
def seg (q : ℂ) (d : ℝ) (s : ℝ) : ℂ := q + ((s * q.im : ℝ) : ℂ) * ((d : ℂ) - Complex.I)

theorem seg_re (q : ℂ) (d s : ℝ) : (seg q d s).re = q.re + s * q.im * d := by
  simp only [seg, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.I_re, Complex.sub_im, Complex.I_im]
  ring

theorem seg_im (q : ℂ) (d s : ℝ) : (seg q d s).im = (1 - s) * q.im := by
  simp only [seg, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.I_re, Complex.sub_im, Complex.I_im]
  ring

theorem seg_zero (q : ℂ) (d : ℝ) : seg q d 0 = q := by
  simp [seg]

theorem continuous_seg (q : ℂ) (d : ℝ) : Continuous (seg q d) := by
  unfold seg
  exact continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)

theorem injOn_seg {q : ℂ} (hq : 0 < q.im) (d : ℝ) : InjOn (seg q d) (Icc 0 1) := by
  intro s _ s' _ h
  have h' := congrArg Complex.im h
  rw [seg_im, seg_im] at h'
  have := mul_right_cancel₀ hq.ne' h'
  linarith

/-- **A cut from a point other than the tip.** -/
theorem exists_cut {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) {p q₀ : ℂ}
    (hp : p ∈ K) (hq₀ : q₀ ∈ K) (hne : q₀ ≠ p) :
    ∃ q ∈ K, q ≠ p ∧ ∃ d : ℝ, ∀ s ∈ Ioc (0 : ℝ) 1, seg q d s ∉ K := by
  by_cases hL : ∃ z ∈ K, z.re < p.re
  · obtain ⟨z, hz, hzp⟩ := hL
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn ⟨p, hp⟩ Complex.continuous_re.continuousOn
    refine ⟨q, hq, ?_, -1, fun s hs hmem => ?_⟩
    · rintro rfl
      have h1 : q.re ≤ z.re := hmin hz
      linarith
    · have h1 : q.re ≤ (seg q (-1) s).re := hmin hmem
      rw [seg_re] at h1
      have him : 0 < q.im := hKH hq
      nlinarith [mul_pos hs.1 him]
  · by_cases hR : ∃ z ∈ K, p.re < z.re
    · obtain ⟨z, hz, hzp⟩ := hR
      obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ Complex.continuous_re.continuousOn
      refine ⟨q, hq, ?_, 1, fun s hs hmem => ?_⟩
      · rintro rfl
        have h1 : z.re ≤ q.re := hmax hz
        linarith
      · have h1 : (seg q 1 s).re ≤ q.re := hmax hmem
        rw [seg_re] at h1
        have him : 0 < q.im := hKH hq
        nlinarith [mul_pos hs.1 him]
    · simp only [not_exists, not_and, not_lt] at hL hR
      refine ⟨q₀, hq₀, hne, 1, fun s hs hmem => ?_⟩
      have h1 := hR _ hmem
      have h2 := hL q₀ hq₀
      rw [seg_re] at h1
      have him : 0 < q₀.im := hKH hq₀
      nlinarith [mul_pos hs.1 him]

/-- The cut set: `K` together with the cut segment. -/
def cutSet (K : Set ℂ) (q : ℂ) (d : ℝ) : Set ℂ := K ∪ arc (seg q d)

theorem isCompact_cutSet {K : Set ℂ} (hK : IsCompact K) (q : ℂ) (d : ℝ) :
    IsCompact (cutSet K q d) :=
  hK.union (isCompact_Icc.image (continuous_seg q d))

theorem isConnected_cutSet {K : Set ℂ} (hKc : IsConnected K) {q : ℂ} (hq : q ∈ K) (d : ℝ) :
    IsConnected (cutSet K q d) :=
  IsConnected.union ⟨q, hq, ⟨0, ⟨le_rfl, zero_le_one⟩, seg_zero q d⟩⟩ hKc
    ((isConnected_Icc zero_le_one).image _ (continuous_seg q d).continuousOn)

theorem locConn_cutSet {K : Set ℂ} (hK : IsCompact K) (hKl : SphereRiemann.LocConn K) {q : ℂ}
    (hqH : 0 < q.im) (d : ℝ) : SphereRiemann.LocConn (cutSet K q d) :=
  HydroTrack.locConn_union hK.isClosed (isCompact_Icc.image (continuous_seg q d)).isClosed hKl
    (N30_1AttachedChart.locConn_arc (continuous_seg q d).continuousOn (injOn_seg hqH d))

/-- The foot of the cut is real. -/
theorem seg_one_im (q : ℂ) (d : ℝ) : (seg q d 1).im = 0 := by
  rw [seg_im]
  ring

/-- **The cut slit window has extended Riemann maps.** Every component of
`half \ pt '' (K ∪ seg)` is the image of the disc under a map extending continuously to the closed
disc. -/
theorem exists_cut_chart {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hKl : SphereRiemann.LocConn K) {q : ℂ} (hq : q ∈ K) (hqH : 0 < q.im) (d : ℝ) {U : Set Sph}
    (hU : IsComp (half \ pt '' cutSet K q d) U) : ∃ f, Extended f disc U := by
  set T : Set Sph := pt '' cutSet K q d with hTdef
  have hTc : IsCompact T := (isCompact_cutSet hK q d).image OnePoint.continuous_coe
  have hTconn : IsConnected T :=
    (isConnected_cutSet hKc hq d).image _ OnePoint.continuous_coe.continuousOn
  have hTl : SphereRiemann.LocConn T :=
    HydroTrack.locConn_pt_image (locConn_cutSet hK hKl hqH d)
  set F := halfᶜ ∪ T with hFdef
  have hfoot : (halfᶜ ∩ T).Nonempty :=
    ⟨pt (seg q d 1), N15_3Acc.mem_compl_half.2 (seg_one_im q d).le,
      ⟨seg q d 1, Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩⟩
  have hFcl : IsClosed F := N15_3Acc.isClosed_compl_half.union hTc.isClosed
  have hFc : IsCompact F := hFcl.isCompact
  have hFconn : IsConnected F := N15_3Acc.isConnected_compl_half.union hfoot hTconn
  have hFn : F.Nontrivial := ⟨pole, Or.inl N15_3Acc.pole_mem_compl_half, pt (-Complex.I),
    Or.inl (N15_3Acc.mem_compl_half.2 (by simp)), fun h => OnePoint.infty_ne_coe _ h⟩
  have hFl : LocallyConnectedSpace F := SphereRiemann.locallyConnectedSpace_of_locConn
    (HydroTrack.locConn_union N15_3Acc.isClosed_compl_half hTc.isClosed
      N15_3Acc.locConn_compl_half hTl)
  have hcompl : Fᶜ = half \ T := by
    ext x
    simp only [hFdef, mem_compl_iff, mem_union, not_or, not_not, Set.mem_sdiff]
  have hUF : IsComp Fᶜ U := by rw [hcompl]; exact hU
  exact SphereRiemann.exists_extended hFc hFconn hFn hFl hUF

end TipCut

end IGBlueprint.Lib.N27_1
