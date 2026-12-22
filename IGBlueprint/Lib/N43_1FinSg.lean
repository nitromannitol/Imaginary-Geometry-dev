import IGBlueprint.Lib.N43_1FinRep
import IGBlueprint.Lib.N27_3FinLaunch
import IGBlueprint.Lib.N27_1FinSeg
import IGBlueprint.Lib.N27_3FinEdge

/-!
# Node 43.1: the raw forms of the segment of a chord and of the edge curve of a ray

`twin_parts`: a simple first stretch of one parametrization of a curve is found in every other
parametrization. `seg_raw`: the segment of a simple chord in a nest of image caps. `edge_raw`: the edge
curve of a stopped ray, in the physical coordinate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal

namespace IGBlueprint.Lib.N43_1Fin

open IGBlueprint IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N27_1Fin (CapChart S0 hat kcap karc kcap_region inest lch phys)
open IGBlueprint.Lib.N27_3Fin (Nst)

local notation "I" => unitInterval

/-- **Stretches of two parametrizations of one curve.** -/
theorem twin_parts {p p' : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw p') {s s' : ℝ} (hs : 0 < s)
    (hss : s < s') (hs' : s' ≤ 1) (hp : InjOn (ex p) (Icc 0 s')) :
    ∃ r r', 0 < r ∧ r < r' ∧ r' ≤ 1 ∧
      Curve.ofRaw (partOf p s s') = Curve.ofRaw (partOf p' r r') ∧ ex p' r = ex p s ∧
      (∀ x ∈ Icc r r', ∃ y ∈ Icc s s', ex p' x = ex p y) ∧
      (∀ x ∈ Icc 0 r', ∃ y ∈ Icc 0 s', ex p' x = ex p y) ∧
      ∀ x ∈ Icc r r', ∀ y ∈ I, y < x → ex p' y = ex p' x → ∀ w ∈ Icc y x, ex p' w = ex p' x := by
  have hs0 : 0 < s' := hs.trans hss
  have sI : s ∈ I := ⟨hs.le, hss.le.trans hs'⟩
  have sI' : s' ∈ I := ⟨hs0.le, hs'⟩
  have hL : 0 < Curve.clock p 1 := clock_pos_of_ne (x := 0) (y := s') fun h1 =>
    hs0.ne (hp ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ h1)
  set e := Curve.ofRaw p with he
  have hr : ∀ x, ex e.rep (phr p x) = ex p x := ex_rep hL
  have hL' : 0 < Curve.clock p' 1 := by
    refine clock_pos_of_rep (x := phr p 0) (y := phr p s') ?_
    rw [← h, hr, hr]
    exact fun h1 => hs0.ne (hp ⟨le_rfl, hs0.le⟩ ⟨hs0.le, le_rfl⟩ h1)
  have hr' : ∀ x, ex e.rep (phr p' x) = ex p' x := by rw [h]; exact ex_rep hL'
  have hinj : ∀ x ∈ Icc 0 s', ∀ y ∈ Icc 0 s', phr p x = phr p y → x = y := fun x hx y hy hxy =>
    hp hx hy (by rw [← hr, ← hr, hxy])
  have h0 : phr p 0 < phr p s := lt_of_le_of_ne (monotone_phr p hs.le) fun h1 =>
    hs.ne (hinj 0 ⟨le_rfl, hs0.le⟩ s ⟨hs.le, hss.le⟩ h1)
  have h1 : phr p s < phr p s' := lt_of_le_of_ne (monotone_phr p hss.le) fun h1 =>
    hss.ne (hinj s ⟨hs.le, hss.le⟩ s' ⟨hs0.le, le_rfl⟩ h1)
  rw [phr_zero hL] at h0
  have h2 : phr p s' ≤ 1 := by rw [← phr_one hL]; exact monotone_phr p hs'
  obtain ⟨r, hr1, hr2⟩ := exists_phr hL' (a := 0) (b := 1) (y := phr p s) zero_le_one
    (by rw [phr_zero hL', phr_one hL']; exact ⟨h0.le, h1.le.trans h2⟩)
  obtain ⟨r', hr1', hr2'⟩ := exists_phr hL' (a := r) (b := 1) (y := phr p s') hr1.2
    (by rw [hr2, phr_one hL']; exact ⟨h1.le, h2⟩)
  have hr0 : 0 < r := lt_of_le_of_ne hr1.1 fun h3 => h0.ne (by rw [← hr2, ← h3, phr_zero hL'])
  have hrr : r < r' := lt_of_le_of_ne hr1'.1 fun h3 => h1.ne (by rw [← hr2, h3, hr2'])
  have hrI' : r' ∈ I := ⟨hr0.le.trans hr1'.1, hr1'.2⟩
  have back : ∀ x ∈ Icc 0 r', ∃ y ∈ Icc 0 s', phr p y = phr p' x := fun x hx => by
    refine exists_phr hL hs0.le ⟨?_, ?_⟩
    · rw [phr_zero hL, ← phr_zero hL']; exact monotone_phr p' hx.1
    · rw [← hr2']; exact monotone_phr p' hx.2
  refine ⟨r, r', hr0, hrr, hr1'.2, ?_, ?_, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy hyx hxy w hw => ?_⟩
  · rw [← ofRaw_part hL sI sI' hss.le, ← ofRaw_part hL' hr1 hrI' hrr.le, hr2, hr2', ← h]
  · rw [← hr', hr2, hr]
  · obtain ⟨y, hy, h3⟩ := exists_phr hL (a := s) (b := s') (y := phr p' x) hss.le
      ⟨by rw [← hr2]; exact monotone_phr p' hx.1, by rw [← hr2']; exact monotone_phr p' hx.2⟩
    exact ⟨y, hy, by rw [← hr', ← h3, hr]⟩
  · obtain ⟨y, hy, h3⟩ := back x hx
    exact ⟨y, hy, by rw [← hr', ← h3, hr]⟩
  · have hx' : x ∈ Icc 0 r' := ⟨hr0.le.trans hx.1, hx.2⟩
    obtain ⟨x₁, hx₁, e1⟩ := back x hx'
    obtain ⟨y₁, hy₁, e2⟩ := back y ⟨hy.1, hyx.le.trans hx.2⟩
    have h3 : y₁ = x₁ := hp hy₁ hx₁ (by rw [← hr, ← hr, e1, e2, hr', hr', hxy])
    have h4 : phr p' y = phr p' x := by rw [← e1, ← e2, h3]
    have h5 : phr p' w = phr p' x := le_antisymm (monotone_phr p' hw.2) (h4 ▸ monotone_phr p' hw.1)
    rw [← hr', h5, hr']

section Seg

variable {G k₀ : ℂ → ℂ} {δ a D : ℝ} {ℓ₃ : ℂ → ℂ}

/-- **The segment of a chord in a nest of image caps.** -/
theorem seg_raw (h : CapChart G δ k₀) (ha : 0 < a) (hD : 0 < D) (hδ : D < δ) {w : Word}
    (hA : (lch w G k₀ δ ℓ₃).valid (inest G k₀ a D)) {c : Curve} (h0 : c.start = pt 0) {b : ℝ}
    (hb : b ∈ Ioc 0 1) (hH : ∀ t ∈ Icc 0 b, ∃ z : ℂ, 0 ≤ z.im ∧ c.run t = pt z)
    (hend : value (c.run b) ∉ closure (kcap a (D / 4))) :
    ∃ F ∈ Ioo 0 b, value (c.run F) ∈ karc a (D / 4) '' I ∧
      (∀ t ∈ Icc 0 F, value (c.run t) ∈ closure (kcap a (D / 4))) ∧
      ∃ p : RawCurve, (lch w G k₀ δ ℓ₃).segment (inest G k₀ a D) c = Curve.ofRaw p ∧
        ∀ u : I, p u = pt (hat G k₀ (value (c.run (F * u)))) := by
  have hri := kcap_region (h := a) (d := D / 4) ha (by linarith)
  have hro := kcap_region (h := a + 2) (d := D / 2) (by linarith) (by linarith)
  have hN : (inest G k₀ a D).valid := h.inest_valid ha hD hδ
  have hS : ∀ v ∈ closure (kcap a (D / 4)), v ∈ S0 δ := fun v hv =>
    h.dom' hri (by linarith) (by linarith) hv
  have hrun : ∀ t ∈ Icc 0 b, c.run t = pt (value (c.run t)) := fun t ht => by
    obtain ⟨z, -, hz⟩ := hH t ht; rw [hz]; rfl
  have him : ∀ t ∈ Icc 0 b, 0 ≤ (value (c.run t)).im := fun t ht => by
    obtain ⟨z, h1, hz⟩ := hH t ht; rw [hz]; exact h1
  have hcont : ContinuousOn (fun t => value (c.run t)) (Icc 0 b) := by
    rw [(OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.continuousOn_iff]
    exact ((N17_2Window.continuous_run c).continuousOn (s := Icc 0 b)).congr fun t ht => (hrun t ht).symm
  have hst : value (c.run 0) = 0 := by
    have : c.run 0 = pt 0 := h0
    rw [this]; rfl
  obtain ⟨F, hF, hFE, hFb⟩ := hri.first_exit hb.1 hcont hst him hend
  have hF1 : F ∈ I := ⟨hF.1.le, hF.2.le.trans hb.2⟩
  have hin : ∀ t ∈ Icc 0 F, value (c.run t) ∈ closure (kcap a (D / 4)) := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1]; exact hri.arc_sub hFE
    · exact (hFb t ⟨ht.1, h1⟩).1
  refine ⟨F, hF, hFE, hin, ?_⟩
  have embed_eq : ∀ u ∈ S0 δ, (lch w G k₀ δ ℓ₃).embed (pt (hat G k₀ u)) = pt u := fun u hu => by
    show pt (N27_1Fin.back G k₀ δ (hat G k₀ u)) = _
    rw [h.back_hat hu]
  have hedge : (inest G k₀ a D).inner.edge.trace = pt '' (hat G k₀ '' (karc a (D / 4) '' I)) := by
    have hreg := h.icap_region (a := a) (d := D / 4) ha (by linarith) (by linarith)
    show (Curve.ofFun (pt ∘ (hat G k₀ ∘ karc a (D / 4)))).trace = _
    rw [N27_1Fin.edge_trace hreg.arc.cont, image_comp]
  set A := (lch w G k₀ δ ℓ₃).embed '' (inest G k₀ a D).inner.edge.trace with hAdef
  have hAe : A = pt '' (karc a (D / 4) '' I) := by
    rw [hAdef, hedge, image_image, image_image]
    exact image_congr fun z hz => embed_eq z (hS z (hri.arc_sub hz))
  have hfirst : c.firstTime A = F := by
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (Or.inr ⟨hF1, ?_⟩)) (le_csInf ⟨1, Or.inl rfl⟩ ?_)
    · rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    · rw [hAe, hrun F ⟨hF.1.le, hF.2.le⟩]; exact ⟨_, hFE, rfl⟩
    · rintro x (rfl | ⟨hx, hxA⟩)
      · exact hF1.2
      · by_contra hlt
        have hlt : x < F := not_le.1 hlt
        have h1 := (hFb x ⟨hx.1, hlt⟩).2
        rw [hAe, hrun x ⟨hx.1, (hlt.trans hF.2).le⟩] at hxA
        obtain ⟨y, hy, he⟩ := hxA
        rw [OnePoint.coe_injective he] at hy
        exact h1 hy
  have hinv := N4_1.continuousOn_inverseOn hN hA
  have hmem : ∀ u : I, F * (u : ℝ) ∈ Icc 0 F := fun u =>
    ⟨mul_nonneg hF.1.le u.2.1, mul_le_of_le_one_right hF.1.le u.2.2⟩
  have hsubI : ∀ u : I, 0 + (F - 0) * (u : ℝ) = F * u := fun u => by ring
  have hcl : ∀ v ∈ closure (kcap a (D / 4)), pt (hat G k₀ v) ∈ closure (onSphere (inest G k₀ a D).inner.inside) := by
    intro v hv
    have hri' := h.icap_region (a := a) (d := D / 4) ha (by linarith) (by linarith)
    have h1 : onSphere (inest G k₀ a D).inner.inside = pt '' (G '' kcap a (D / 4)) := hri'.onS
    rw [h1, hri'.closure_pt, h.closure_image hri (by linarith) (by linarith)]
    exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have hpart : ∀ u : I, N4_5B.partP c 0 F u = pt (value (c.run (F * u))) := fun u => by
    show c.run (0 + (F - 0) * u) = _
    rw [hsubI, ← hrun _ ⟨(hmem u).1, (hmem u).2.trans hF.2.le⟩]
  have hpK : ∀ u : I, N4_5B.partP c 0 F u ∈
      (lch w G k₀ δ ℓ₃).embed '' closure (onSphere (inest G k₀ a D).inner.inside) := fun u =>
    ⟨_, hcl _ (hin _ (hmem u)), by rw [embed_eq _ (hS _ (hin _ (hmem u))), hpart]⟩
  have hval : ∀ u : I, InverseOn (lch w G k₀ δ ℓ₃).embed (closure (onSphere (inest G k₀ a D).outer.inside))
      (N4_5B.partP c 0 F u) = pt (hat G k₀ (value (c.run (F * u)))) := fun u => by
    have h2 : pt (hat G k₀ (value (c.run (F * u)))) ∈ closure (onSphere (inest G k₀ a D).outer.inside) :=
      N4_1.closure_inner_subset hN (hcl _ (hin _ (hmem u)))
    have h4 := embed_eq _ (hS _ (hin _ (hmem u)))
    have h3 := Classical.epsilon_spec (p := fun x => x ∈ closure (onSphere (inest G k₀ a D).outer.inside) ∧
      (lch w G k₀ δ ℓ₃).embed x = N4_5B.partP c 0 F u) ⟨_, h2, by rw [h4, hpart]⟩
    exact hA.2.2.2.1 h3.1 h2 (h3.2.trans ((hpart u).trans h4.symm))
  refine ⟨N17_2Chart.comp _ (N4_5B.partP c 0 F) hinv hpK, ?_, hval⟩
  show (c.through A).map _ = _
  unfold Curve.through
  rw [hfirst, N4_5B.part_eq]
  exact N17_2Chart.map_ofRaw (N4_1.isCompact_F hN hA) hpK hinv

end Seg

/-- **The edge curve of a stopped ray.** -/
theorem edge_raw {e : PlaneRay} {T τ : ℝ} (hg : e.geometricTo T) (hτ : τ < T) {o : Opening} (hz : 0 < o.z.im)
    (ho : o.a.w = -e.U τ) {N : Nest} (hN : N.valid) {V : Window} (hT : e.η T ∉ points V)
    (hmap : MapsTo (phys (e.trace τ) o) (closure (points N.outer.inside)) (points V)) :
    ∃ L : ℝ, 0 < L ∧ τ + L ≤ T ∧ ∃ p : RawCurve, o.toEdge N (e.inward τ) = Curve.ofRaw p ∧
      ∀ u : I, ∃ ζ : ℂ, p u = pt ζ ∧ 0 ≤ ζ.im ∧ phys (e.trace τ) o ζ = e.η (τ + L * u) := by
  obtain ⟨hpos, hlt, -, hclos⟩ := N27_3Fin.clock_of hg hτ hz ho hN hT hmap
  set r := e.inward τ with hr
  set L := o.exitClock N r with hL
  have hL0 : (0 : ℝ) < L := NNReal.coe_pos.2 hpos
  set zz : ℝ≥0 → ℂ := fun t => o.inv (r.tip t) with hzz
  have hle : ∀ t : ℝ≥0, t ≤ L → τ + t ≤ T := fun t ht => by
    have : (t : ℝ) ≤ L := NNReal.coe_le_coe.2 ht
    linarith
  have hF : ∀ t ≤ L, phys (e.trace τ) o (zz t) = e.η (τ + t) := fun t ht => by
    show N24_3Fin.F _ (o.f (o.inv (r.tip t))) = _
    rw [N24_1Fin.f_inv hz (hclos t ht).1]
    exact (N27_1Fin.inward_tip_spec hg (hle t ht)).2.2
  have hcont : ContinuousOn zz (Icc 0 L) := by
    have h1 : ContinuousOn r.tip (Icc 0 L) := ((hg.2.2.2 τ hτ.le).2.2.1).mono fun t ht => hle t ht.2
    exact fun t ht => (N27_1Fin.continuousAt_inv (hclos t ht.2).1).comp_continuousWithinAt (h1 t ht)
  have hmem : ∀ u : I, ((L : ℝ) * u).toNNReal ≤ L := fun u => by
    rw [Real.toNNReal_le_iff_le_coe]; exact mul_le_of_le_one_right hL0.le u.2.2
  have hpc : Continuous fun u : I => pt (zz ((L : ℝ) * u).toNNReal) :=
    (OnePoint.continuous_coe (X := ℂ)).comp (hcont.comp_continuous (continuous_real_toNNReal.comp
      (continuous_const.mul continuous_subtype_val)) fun u => ⟨zero_le, hmem u⟩)
  refine ⟨L, hL0, hlt.le, ⟨_, hpc⟩, N17_2Chart.ofFun_eq fun u => rfl, fun u =>
    ⟨zz ((L : ℝ) * u).toNNReal, rfl, N25_6Fin.clos_im hN.1 (hclos _ (hmem u)).2, ?_⟩⟩
  rw [hF _ (hmem u), Real.coe_toNNReal _ (mul_nonneg hL0.le u.2.1)]

end IGBlueprint.Lib.N43_1Fin
