import IGBlueprint.Lib.N6_4IntAccess
import IGBlueprint.Lib.N6_4CapBank
import IGBlueprint.Lib.N6_4TipLimit
import InteractingSLE.Spec.Ito.Loewner
import InteractingSLE.Spec.Supplement.SB2PqPull

/-! Node 6.4, interior tips. The bridge from two-chart comparison data to the
hypotheses of the interior piece comparison. For bank views over an affine
image of a valid cap, read through a matched chart, the two post-stop
physical images agree along the comparison map of the two traces, and the
argument difference of the two receiving coordinates is the continued
argument of the comparison map. Hence the comparison map tends to zero
inside the half-plane and the argument difference tends to zero. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6Component IGBlueprint.Lib.N4_6PostPhys IGBlueprint.Lib.N4_6ClearArc
open IGBlueprint.Lib.N4_6ComponentLive IGBlueprint.Lib.N4_6MatchedAccess
open IGBlueprint.Lib.N4_6CommonReceiver IGBlueprint.Lib.N4_6ChartMeas IGBlueprint.Lib.N4_6PostForward
open QuantumZipper (Hbar fwdMap fwdMapInv fwdHull)

/-- **Interior bridge.** Near the tip the comparison map of the two traces
relates the two post-stop physical images, and the argument difference of the
two receiving coordinates is its continued argument. -/
theorem int_bridge_eventually {v w : Word} (hv : v.ordered) (hvr : v.ready) (hw : w.ready)
    {M : MatchChart v w} {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ} (hfit : CapFitsOn M s C x ρ)
    (T : TwoChart) {a b : Stage} (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q) (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (hT1 : EqOn T.W₁ a.toDrive.realDriver (Icc 0 T.t)) (hT2 : EqOn T.W₂ b.toDrive.realDriver (Icc 0 T.q))
    (hTt : T.t = t) (hTq : T.q = q) (hTf : T.f = M.f) (hTa : T.a = M.a) (hTD : T.D = points M.W)
    {p₀ : ℂ} (hp₀ : p₀ ∈ points C.inside) (htip : pt (a.η t) = (bankA v x ρ).f (pt p₀)) :
    ∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ), T.ψ z ∈ QuantumZipper.H ∧
      postPhys C (bankA v x ρ) a t z = postPhys C (bankB M x ρ) b q (T.ψ z) ∧
      (bankB M x ρ).a (postPhys C (bankA v x ρ) a t z) - (bankA v x ρ).a (postPhys C (bankA v x ρ) a t z) +
        (N37_3.logTerm b.toDrive.realDriver q
            (postForward (bankB M x ρ) b q (postPhys C (bankA v x ρ) a t z)) -
          N37_3.logTerm a.toDrive.realDriver t
            (postForward (bankA v x ρ) a t (postPhys C (bankA v x ρ) a t z))) = T.μ z := by
  have hA := bankA_good_on hvr hC hfit.pos hfit.ray hfit.free
  have hB := bankB_good_on hv hw hC hfit
  obtain ⟨r,hr,-,-,hcol,-⟩ :=
    exists_int_collar hA C.inside.isOpen subset_rfl hp₀ hga hWa ha0 ht0 htL htip
  obtain ⟨-,-,hZHa,-⟩ := zipChart_geom hga hWa ha0 ht0 htL
  obtain ⟨-,-,hZHb,-⟩ := zipChart_geom hgb hWb hb0 hq0 hqL
  obtain ⟨l,r',hl,hr',hlive⟩ := T.live_interval
  obtain ⟨-,δ,hδ,hδs⟩ := hlive 0 ⟨hl,lt_trans T.xi_pos hr'⟩
  have hL : T.Live (ball ((0 : ℝ) : ℂ) δ ∩ QuantumZipper.H) :=
    ⟨fun ζ hζ => hζ.2,fun ζ hζ => hδs ζ hζ⟩
  have hmem : ball (0 : ℂ) (min r δ) ∩ QuantumZipper.H ∈ 𝓝[QuantumZipper.H] (0 : ℂ) :=
    Filter.inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ (lt_min hr hδ))) self_mem_nhdsWithin
  have hWra : Continuous a.toDrive.realDriver := hWa.comp continuous_real_toNNReal
  have hWrb : Continuous b.toDrive.realDriver := hWb.comp continuous_real_toNNReal
  have eInv1 : fwdMapInv T.W₁ T.t = fwdMapInv a.toDrive.realDriver T.t :=
    InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc T.hW₁ hWra T.ht.le fun r hr => hT1 hr
  have eInv2 : fwdMapInv T.W₂ T.q = fwdMapInv b.toDrive.realDriver T.q :=
    InteractingSLE.Theorem14.SB.Pq.fwdMapInv_eq_of_eqOn_Icc T.hW₂ hWrb T.hq fun r hr => hT2 hr
  have eLog1 (w : ℂ) : N37_3.logTerm a.toDrive.realDriver T.t w = N37_3.logTerm T.W₁ T.t w := by
    unfold N37_3.logTerm
    rw [eInv1,InteractingSLE.Ito.logDerivFwd_congr_of_eqOn hT1 T.ht.le le_rfl]
  have eLog2 (w : ℂ) : N37_3.logTerm b.toDrive.realDriver T.q w = N37_3.logTerm T.W₂ T.q w := by
    unfold N37_3.logTerm
    rw [eInv2,InteractingSLE.Ito.logDerivFwd_congr_of_eqOn hT2 T.hq le_rfl]
  filter_upwards [hmem] with z hz
  have hzH : (0 : ℝ) < z.im := hz.2
  have hzr : z ∈ ball (0 : ℂ) r ∩ Hbar := ⟨ball_subset_ball (min_le_left _ _) hz.1,
    show (0 : ℝ) ≤ z.im from hzH.le⟩
  have hzδ : z ∈ ball ((0 : ℝ) : ℂ) δ ∩ QuantumZipper.H := by
    refine ⟨?_,hz.2⟩
    rw [Complex.ofReal_zero]
    exact ball_subset_ball (min_le_right _ _) hz.1
  obtain ⟨-,hpcl,hpe⟩ := hcol z hzr
  have hu : a.unzip t z = fwdMapInv T.W₁ T.t z := by rw [eInv1,hTt]; rfl
  have haff : aff x ρ (postPhys C (bankA v x ρ) a t z) = fwdMapInv T.W₁ T.t z := by
    rw [← hu]
    apply OnePoint.coe_injective
    change (bankA v x ρ).f (pt (postPhys C (bankA v x ρ) a t z)) = pt (a.unzip t z)
    rw [hpe,hZHa z hz.2]
  have hBp : (bankB M x ρ).f (pt (postPhys C (bankA v x ρ) a t z)) =
      pt (M.f (aff x ρ (postPhys C (bankA v x ρ) a t z))) := hfit.Φ_aff hC hpcl
  have hψH : T.ψ z ∈ QuantumZipper.H := hL.maps hzδ
  have hinvB : fwdMapInv T.W₂ T.q (T.ψ z) = T.f (fwdMapInv T.W₁ T.t z) := hL.inv hzδ
  have hub : b.unzip q (T.ψ z) = fwdMapInv T.W₂ T.q (T.ψ z) := by rw [eInv2,hTq]; rfl
  have hBz : (bankB M x ρ).f (pt (postPhys C (bankA v x ρ) a t z)) = b.zipChart q (pt (T.ψ z)) := by
    rw [hBp,hZHb _ hψH,hub,hinvB,hTf,haff]
  have e1 : postPhys C (bankB M x ρ) b q (T.ψ z) = postPhys C (bankA v x ρ) a t z := by
    unfold postPhys
    rw [← hBz,inverse_left hB hpcl]
    rfl
  have hfA : postForward (bankA v x ρ) a t (postPhys C (bankA v x ρ) a t z) = z := by
    change fwdMap a.toDrive.realDriver t (aff x ρ (postPhys C (bankA v x ρ) a t z)) = z
    rw [haff,← hTt,← InteractingSLE.Ito.fwdMap_congr_of_eqOn hT1]
    exact QuantumZipper.RS.fwdMap_fwdMapInv T.hW₁ T.hW₁0 T.ht.le hz.2
  have hfB : postForward (bankB M x ρ) b q (postPhys C (bankA v x ρ) a t z) = T.ψ z := by
    change fwdMap b.toDrive.realDriver q
      (value ((bankB M x ρ).f (pt (postPhys C (bankA v x ρ) a t z)))) = T.ψ z
    rw [hBp,haff,← hTq,← InteractingSLE.Ito.fwdMap_congr_of_eqOn hT2,← hTf]
    rfl
  refine ⟨hψH,e1.symm,?_⟩
  rw [hfA,hfB]
  change M.a (aff x ρ (postPhys C (bankA v x ρ) a t z)) - 0 +
    (N37_3.logTerm b.toDrive.realDriver q (T.ψ z) - N37_3.logTerm a.toDrive.realDriver t z) = T.μ z
  rw [haff,← hTt,← hTq,← hTa,eLog1,eLog2]
  unfold TwoChart.μ
  ring

/-- **Interior bridge, limits.** At a fresh interior tip of the second trace
the comparison map tends to zero inside the half-plane, it relates the two
post-stop physical images near zero, and the argument difference of the two
receiving coordinates tends to zero. These are the comparison hypotheses of
`compare_interior_pieces`. -/
theorem int_bridge {v w : Word} (hv : v.ordered) (hvr : v.ready) (hw : w.ready)
    {M : MatchChart v w} {s : Side} {C : Cap} (hC : C.valid) {x ρ : ℝ} (hfit : CapFitsOn M s C x ρ)
    (T : TwoChart) {a b : Stage} (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0)
    {t q : ℝ≥0} (ht0 : 0 < t) (hq0 : 0 < q) (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (hT1 : EqOn T.W₁ a.toDrive.realDriver (Icc 0 T.t)) (hT2 : EqOn T.W₂ b.toDrive.realDriver (Icc 0 T.q))
    (hTt : T.t = t) (hTq : T.q = q) (hTf : T.f = M.f) (hTa : T.a = M.a) (hTD : T.D = points M.W)
    (htipT : T.f (T.η₁ T.t) = T.η₂ T.q) (hH : T.η₂ T.q ∈ QuantumZipper.H)
    (hfresh : T.η₂ T.q ∉ T.η₂ '' Ico 0 T.q)
    {p₀ : ℂ} (hp₀ : p₀ ∈ points C.inside) (htip : pt (a.η t) = (bankA v x ρ).f (pt p₀)) :
    Tendsto T.ψ (𝓝[QuantumZipper.H] 0) (𝓝[QuantumZipper.H] 0) ∧
      (∀ᶠ z in 𝓝[QuantumZipper.H] (0 : ℂ),
        postPhys C (bankA v x ρ) a t z = postPhys C (bankB M x ρ) b q (T.ψ z)) ∧
      Tendsto (fun z => (bankB M x ρ).a (postPhys C (bankA v x ρ) a t z) -
          (bankA v x ρ).a (postPhys C (bankA v x ρ) a t z) +
        (N37_3.logTerm b.toDrive.realDriver q
            (postForward (bankB M x ρ) b q (postPhys C (bankA v x ρ) a t z)) -
          N37_3.logTerm a.toDrive.realDriver t
            (postForward (bankA v x ρ) a t (postPhys C (bankA v x ρ) a t z))))
        (𝓝[QuantumZipper.H] 0) (𝓝 0) := by
  have hev := int_bridge_eventually hv hvr hw hC hfit T hga hWa ha0 hgb hWb hb0 ht0 hq0 htL hqL
    hT1 hT2 hTt hTq hTf hTa hTD hp₀ htip
  have hTq0 : 0 < T.q := by rw [hTq]; exact_mod_cast hq0
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨TwoChart.tip_limit (T := T) hTq0 htipT hH hfresh,
    hev.mono fun z hz => hz.1⟩,hev.mono fun z hz => hz.2.1,?_⟩
  exact (TwoChart.tip_turn (T := T)).congr' (hev.mono fun z hz => hz.2.2.symm)

end IGBlueprint.Lib.N6_4
