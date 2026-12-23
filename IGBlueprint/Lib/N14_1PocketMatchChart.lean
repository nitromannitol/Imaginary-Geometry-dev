import IGBlueprint.Lib.N14_1PocketRoot
import IGBlueprint.Lib.N14_1Between
import IGBlueprint.Lib.N14_1Law
import IGBlueprint.Lib.N14_1Right
import IGBlueprint.Lib.N3_2FreeShore
import IGBlueprint.Lib.N6_4TransRaw
import IGBlueprint.Lib.N6_4Tip
import SmallGammaGeodesics.CC.Pullback

/-!
The inverse of a pocket chart, as a matched chart from the global word to the word
of the pocket (node 14.1, existence at four).
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

/-- The word seen in the coordinates of a pocket on the side `s`. -/
def pocketWord (w : Word) (f : SphereMap) : Side → Word
  | .left => ⟨w.rechart f .left, []⟩
  | .right => ⟨[], w.rechart f .right⟩

theorem ray_eq_of_mem {s t : Side} {x : ℝ} (hs : x ∈ s.ray) (ht : x ∈ t.ray) : t = s := by
  have h1 : 0 < s.sign * x := hs
  have h2 : 0 < t.sign * x := ht
  cases s <;> cases t <;> simp only [Side.sign] at h1 h2 <;> first | rfl | (exfalso; linarith)

theorem exists_matchChart_pocket {v : Word} (hv : v.ordered) {c : Curve} (hc : N4_5I.Good c)
    {s : Side} (hav : Disjoint c.realTrace s.ray) {p : Pocket} (hp : p.ofChord c)
    (hps : p.side = s) :
    p.chart (pt 0) = pt 0 ∧ p.chart pole = pole ∧
    ∃ M : N6_4.MatchChart v (pocketWord v p.chart s), M.I = s.ray ∧ M.W = p.dom ∧
      (∀ z ∈ points M.W ∪ Complex.ofReal '' M.I, p.chart (pt (M.f z)) = pt z ∧
        M.Φ (pt z) = InverseOn p.chart (closure half) (pt z)) := by
  have hfl := first_last hc.1 hc.2.1 hc.2.2.1 hp (hps ▸ hav)
  have h0 : p.chart (pt 0) = pt 0 := by rw [show p.chart (pt 0) = c.run p.first from hp.2.2.2.2.1.1.2.1, hfl.1, hc.2.1]
  have h1 : p.chart pole = pole := by rw [show p.chart pole = c.run p.last from hp.2.2.2.2.1.1.2.2, hfl.2, hc.2.2.1]
  have hsc := hp.2.2.2.2.1
  have hbase : p.base = s.physicalRay := base_eq hc hav hp hps
  have hbank : bank p.chart s = s.physicalRay := by rw [← hps] at hbase ⊢; exact hbase
  set g : ℂ → ℂ := localCoord p.chart with hg
  set Φ : SphereMap := InverseOn p.chart (closure half) with hΦ
  set f : ℂ → ℂ := fun z => value (Φ (pt z)) with hf
  have hcj := N6_4.chart_inj hp
  have hcc := N6_4.chart_cont hp
  have hΦc : ContinuousOn Φ (p.chart '' closure half) :=
    continuousOn_inverseOn N6_4.isCompact_closure_half hcc hcj
  -- points of the pocket
  have hdom : ∀ z ∈ points p.dom, f z ∈ H ∧ p.chart (pt (f z)) = pt z ∧ Φ (pt z) = pt (f z) := by
    intro z hz
    have h := N6_4.inverseOn_dom hp (show pt z ∈ onSphere p.dom from mem_image_of_mem pt hz)
    obtain ⟨q, hq, hqe⟩ := h.1
    have hfz : f z = q := by
      show value (Φ (pt z)) = q
      rw [hΦ, ← hqe]; rfl
    have hΦz : Φ (pt z) = pt (f z) := by rw [hfz]; exact hqe.symm
    refine ⟨hfz ▸ hq, ?_, hΦz⟩
    rw [← hΦz]; exact h.2
  -- points of the base
  have hrayp : ∀ x ∈ s.ray, ∃ t ∈ s.ray, f x = t ∧ p.chart (pt (t : ℂ)) = pt (x : ℂ) ∧
      Φ (pt (x : ℂ)) = pt (t : ℂ) := by
    intro x hx
    have : realPt x ∈ bank p.chart s := by rw [hbank]; exact ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, he⟩ := this
    have hΦx : Φ (pt (x : ℂ)) = pt (t : ℂ) := by
      show Φ (realPt x) = realPt t
      rw [← he, hΦ]
      exact N6_4.inverseOn_self (N9_8.realPt_mem_closure_half t) hcj
    refine ⟨t, ht, ?_, he, hΦx⟩
    show value (Φ (pt (x : ℂ))) = t
    rw [hΦx]; rfl
  have hall : ∀ z ∈ points p.dom ∪ Complex.ofReal '' s.ray,
      p.chart (pt (f z)) = pt z ∧ Φ (pt z) = pt (f z) ∧ pt z ∈ p.chart '' closure half := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · have h := hdom z hz
      exact ⟨h.2.1, h.2.2, pt (f z), subset_closure (mem_image_of_mem pt h.1), h.2.1⟩
    · obtain ⟨t, -, hft, he, hΦx⟩ := hrayp x hx
      rw [hft]
      exact ⟨he, hΦx, pt (t : ℂ), N9_8.realPt_mem_closure_half t, he⟩
  have hgf : ∀ z ∈ points p.dom ∪ Complex.ofReal '' s.ray, g (f z) = z := by
    intro z hz
    show value (p.chart (pt (f z))) = z
    rw [(hall z hz).1]; rfl
  -- holomorphy
  have hgH : points p.dom = g '' H := by
    ext z
    constructor
    · intro hz
      exact ⟨f z, (hdom z hz).1, hgf z (Or.inl hz)⟩
    · rintro ⟨w, hw, rfl⟩
      have : p.chart (pt w) ∈ onSphere p.dom := by
        rw [← N9_8.image_half hp]; exact mem_image_of_mem _ (mem_image_of_mem pt hw)
      obtain ⟨y, hy, hye⟩ := this
      have : g w = y := by show value (p.chart (pt w)) = y; rw [← hye]; rfl
      rw [this]; exact hy
  have hne : ∀ w ∈ H, p.chart (pt w) ≠ pole := by
    intro w hw he
    have : p.chart (pt w) ∈ onSphere p.dom := by
      rw [← N9_8.image_half hp]; exact mem_image_of_mem _ (mem_image_of_mem pt hw)
    rw [he] at this
    obtain ⟨y, -, hye⟩ := this
    exact OnePoint.coe_ne_infty y hye
  have hgd : DifferentiableOn ℂ g H := fun w hw =>
    (hsc.1.1.1.2.2.2.2 w (mem_image_of_mem pt hw) (hne w hw)).differentiableWithinAt
  have hgi : InjOn g H := by
    intro a ha b hb hab
    have hval : ∀ w ∈ H, pt (g w) = p.chart (pt w) := by
      intro w hw
      show pt (value (p.chart (pt w))) = p.chart (pt w)
      rcases h : p.chart (pt w) with _ | y
      · exact absurd h (hne w hw)
      · rfl
    have he : p.chart (pt a) = p.chart (pt b) := by rw [← hval a ha, ← hval b hb, hab]
    exact OnePoint.coe_injective
      (hcj (subset_closure (mem_image_of_mem pt ha)) (subset_closure (mem_image_of_mem pt hb)) he)
  have hfg : ∀ w ∈ H, f (g w) = w := by
    intro w hw
    have hz : g w ∈ points p.dom := by rw [hgH]; exact mem_image_of_mem g hw
    exact hgi (hdom _ hz).1 hw (hgf _ (Or.inl hz))
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hfd : ∀ z ∈ points p.dom, HasDerivAt f (deriv g (f z))⁻¹ z := fun z hz =>
    SmallGammaGeodesics.CC.hasDerivAt_leftInv hHo hgd hgi hfg (hgH ▸ hz)
  have hfcont : ContinuousOn f (points p.dom ∪ Complex.ofReal '' s.ray) := by
    have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
    rw [hind.continuousOn_iff]
    refine ContinuousOn.congr (hΦc.comp (OnePoint.continuous_coe).continuousOn
      fun z hz => (hall z hz).2.2) fun z hz => ?_
    exact ((hall z hz).2.1).symm
  have hdo : IsOpen (points p.dom) := p.dom.isOpen
  have hgder : ∀ z ∈ points p.dom, deriv g (f z) ≠ 0 := by
    intro z hz h
    have hcomp : HasDerivAt (g ∘ f) (deriv g (f z) * (deriv g (f z))⁻¹) z :=
      ((hgd.differentiableAt (hHo.mem_nhds (hdom z hz).1)).hasDerivAt).comp z (hfd z hz)
    have hid : HasDerivAt (g ∘ f) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq
      (eventually_of_mem (hdo.mem_nhds hz) fun y hy => hgf y (Or.inl hy))
    have := hcomp.unique hid
    rw [h, zero_mul] at this
    exact zero_ne_one this
  have hSC : StripChart p.chart (onSphere p.dom) (pt 0) pole := by
    have := hsc
    rw [hfl.1, hfl.2, hc.2.1, hc.2.2.1] at this
    exact this
  have hmono : StrictMonoOn (fun t : ℝ => (g t).re) s.ray := by
    cases s with
    | left =>
      have e : Side.left.ray = Iio 0 := by
        ext x; simp only [Side.ray, Side.sign, mem_setOf_eq, mem_Iio]; constructor <;> intro h <;>
          linarith
      rw [e]
      exact left_strictMono_Iio hSC hbank
    | right =>
      have e : Side.right.ray = Ioi 0 := by
        ext x; simp only [Side.ray, Side.sign, mem_setOf_eq, mem_Ioi]; constructor <;> intro h <;>
          linarith
      rw [e]
      exact right_strictMono_Ioi hSC hbank
  have hfim : ∀ x ∈ s.ray, (f x).im = 0 ∧ (f x).re ∈ s.ray ∧ (g ((f x).re : ℂ)).re = x := by
    intro x hx
    obtain ⟨t, ht, hft, -, -⟩ := hrayp x hx
    have h := hgf (x : ℂ) (Or.inr (mem_image_of_mem _ hx))
    rw [hft] at h ⊢
    refine ⟨Complex.ofReal_im t, by simpa using ht, ?_⟩
    simp only [Complex.ofReal_re, h]
  have hfm : StrictMonoOn (fun x : ℝ => (f x).re) s.ray := by
    intro x hx y hy hxy
    refine lt_of_not_ge fun hle => ?_
    have := hmono.monotoneOn (hfim y hy).2.1 (hfim x hx).2.1 hle
    simp only [(hfim x hx).2.2, (hfim y hy).2.2] at this
    linarith
  have hfinj : InjOn f (points p.dom ∪ Complex.ofReal '' s.ray) := fun a ha b hb hab => by
    rw [← hgf a ha, ← hgf b hb, hab]
  have hcal := hp.2.2.2.2.2.2.2.2.2
  have harg : ContinuousOn p.arg H := hcal.1.1
  have hfmaps : MapsTo f (points p.dom) H := fun z hz => (hdom z hz).1
  have hlift : Lift (points p.dom) f fun z => -p.arg (f z) := by
    refine ⟨(harg.comp (hfcont.mono subset_union_left) hfmaps).neg, fun z hz => ?_⟩
    have hA := hcal.1.2 (f z) (hfmaps hz)
    rw [(hfd z hz).deriv]
    refine ⟨inv_ne_zero (hgder z hz), ?_⟩
    conv_lhs => rw [hA.2]
    rw [mul_inv, norm_inv, ofReal_inv]
    congr 1
    rw [cis, cis, ← Complex.exp_neg]
    push_cast
    ring_nf
  have harg0 : ∀ x ∈ s.ray, Tendsto (fun z => -p.arg (f z)) (𝓝[points p.dom] (x : ℂ)) (𝓝 0) := by
    intro x hx
    obtain ⟨t, ht, hft, -, -⟩ := hrayp x hx
    have hfx : Tendsto f (𝓝[points p.dom] (x : ℂ)) (𝓝[H] (t : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun z hz => hfmaps hz⟩
      rw [← hft]
      exact (hfcont (x : ℂ) (Or.inr (mem_image_of_mem _ hx))).mono_left
        (nhdsWithin_mono _ subset_union_left)
    have h := hcal.2 t (hps ▸ ht)
    simpa using (h.comp hfx).neg
  have hcollar : ∀ x ∈ s.ray, ∃ ε > 0, ∀ z : ℂ, ‖z - x‖ < ε → 0 < z.im → z ∈ points p.dom := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := half_ball_subset_pocket hp (y := x) (by rw [hbase]; exact ⟨x, hx, rfl⟩)
    exact ⟨r, hr, fun z hz hzi => hsub ⟨by rwa [Metric.mem_ball, dist_eq_norm], hzi⟩⟩
  have hmarks : ∀ x ∈ s.ray, x ∉ v.marks → (f x).re ∉ (pocketWord v p.chart s).marks := by
    intro x hx hxv hmem
    have hfx := hfim x hx
    have hne0 : (f x).re ≠ 0 := by
      intro h
      have h' : 0 < s.sign * (f x).re := hfx.2.1
      rw [h, mul_zero] at h'
      exact lt_irrefl _ h'
    rcases hmem with h | h
    · exact hne0 h
    apply hxv
    refine Or.inr ?_
    cases s with
    | left =>
      rcases h with ⟨i, hi⟩ | ⟨i, -⟩
      swap
      · exact i.elim0
      have hlen : (v.rechart p.chart .left).length = v.left.length := by simp [rechart_eq]
      have hget : (pocketWord v p.chart .left).xL i = pm p.chart (v.xL (Fin.cast hlen i)) := by
        show ((v.rechart p.chart .left)[(i : ℕ)]'i.2).1 = pm p.chart (v.left[(i : ℕ)]'(hlen ▸ i.2)).1
        simp [Word.rechart, Word.atSide, Side.select, pm]
      rw [hget] at hi
      rcases (hv.2.1 (Fin.cast hlen i)).lt_or_eq with hy | hy
      · have hsp := preMark_spec hSC hbank hy
        have : pm p.chart (v.xL (Fin.cast hlen i)) =
            preMark p.chart .left (realPt (v.xL (Fin.cast hlen i))) := by
          simp [pm, hy.ne]
        rw [this] at hi
        refine Or.inl ⟨Fin.cast hlen i, ?_⟩
        rw [← hfx.2.2, ← hi]
        exact hsp.2.symm
      · rw [hy] at hi
        exact absurd (by rw [← hi]; simp [pm]) hne0
    | right =>
      rcases h with ⟨i, -⟩ | ⟨i, hi⟩
      · exact i.elim0
      have hlen : (v.rechart p.chart .right).length = v.right.length := by simp [rechart_eq_right]
      have hget : (pocketWord v p.chart .right).xR i = pmR p.chart (v.xR (Fin.cast hlen i)) := by
        show ((v.rechart p.chart .right)[(i : ℕ)]'i.2).1 =
          pmR p.chart (v.right[(i : ℕ)]'(hlen ▸ i.2)).1
        simp [Word.rechart, Word.atSide, Side.select, pmR]
      rw [hget] at hi
      rcases (hv.2.2.2 (Fin.cast hlen i)).lt_or_eq with hy | hy
      · have hsp := preMarkR_spec hSC hbank hy
        have : pmR p.chart (v.xR (Fin.cast hlen i)) =
            preMark p.chart .right (realPt (v.xR (Fin.cast hlen i))) := by
          simp [pmR, hy.ne']
        rw [this] at hi
        refine Or.inr ⟨Fin.cast hlen i, ?_⟩
        rw [← hfx.2.2, ← hi]
        exact hsp.2.symm
      · rw [← hy] at hi
        exact absurd (by rw [← hi]; simp [pmR]) hne0
  have hcum : ∀ x ∈ s.ray, ∀ s' : Side, x ∈ s'.ray →
      v.cum s' |x| = (pocketWord v p.chart s).cum s' |(f x).re| := by
    intro x hx s' hx'
    obtain rfl : s' = s := ray_eq_of_mem hx hx'
    have hfx := hfim x hx
    have habs : |(f x).re| = s'.sign * (f x).re := abs_of_ray hfx.2.1
    cases s' with
    | left =>
      have hneg : (f x).re < 0 := by
        have h' : 0 < (-1 : ℝ) * (f x).re := hfx.2.1
        linarith
      have h := cum_rechart_left hSC hbank hv (t := -(f x).re) (by linarith)
      rw [abs_of_neg hneg]
      show v.cum .left |x| = (⟨v.rechart p.chart .left, []⟩ : Word).cum .left (-(f x).re)
      rw [h, neg_neg]
      exact congrArg (fun y => v.cum .left |y|) hfx.2.2.symm
    | right =>
      have hpos : 0 < (f x).re := by
        have h' : 0 < (1 : ℝ) * (f x).re := hfx.2.1
        linarith
      have h := cum_rechart_right hSC hbank hv (t := (f x).re) hpos
      rw [abs_of_pos hpos]
      show v.cum .right |x| = (⟨[], v.rechart p.chart .right⟩ : Word).cum .right (f x).re
      rw [h]
      exact congrArg (fun y => v.cum .right |y|) hfx.2.2.symm
  refine ⟨h0, h1, {
    Φ := Φ, f := f, a := fun z => -p.arg (f z), W := p.dom, I := s.ray, W_sub := ?_,
    I_open := isOpen_ray s, collar := hcollar, Φ_pt := fun z hz => (hall z hz).2.1,
    cont := hfcont, inj := hfinj,
    diff := fun z hz => (hfd z hz).differentiableAt.differentiableWithinAt,
    maps := hfmaps, real := fun x hx => (hfim x hx).1, mono := hfm, lift := hlift,
    arg_lim := harg0,
    side := fun x hx s' hx' => by
      obtain rfl : s' = s := ray_eq_of_mem hx hx'
      exact (hfim x hx).2.1,
    marks := hmarks, cum := hcum }, rfl, rfl, fun z hz => ⟨(hall z hz).1, rfl⟩⟩
  obtain ⟨z0, hz0, hcomp⟩ := hp.2.2.2.1
  intro z hz
  rw [hcomp] at hz
  exact (connectedComponentIn_subset _ _ hz).1

end IGBlueprint.Lib.N14_1
