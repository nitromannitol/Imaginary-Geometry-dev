import IGBlueprint.Lib.PrintedP5Exit
import IGBlueprint.Lib.PrintedP5Geom
import IGBlueprint.Lib.PrintedP5Couple
import IGBlueprint.Lib.PrintedP5Ground
import IGBlueprint.Lib.N25_6FinCollar
import IGBlueprint.Lib.N24_2FinPath
import IGBlueprint.Lib.N27_4_ArcClock
import IGBlueprint.Lib.N27_5FinKer
import IGBlueprint.Lib.N78_MxdFol
import IGBlueprint.S28Graph

/-!
# IG IV 1.7, one path from a regular point, in a proper domain

One path of the conic field from a point away from the singularity, stopped when it first leaves
a travel disc about that point: it is read from the field, it is the translate of a centred ray,
and the conditional law of the field given the path is Gaussian with the boundary values of that
ray. The constant added to these values is an integer multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N22_1Fin

theorem offExit_proper (b : Background) (p : Seed) (u : ℂ) (v : ℝ)
    (hp : p.good) (hk : p.q < 4) (hb : b.fits p)
    (d : TravelDisk) (hd : d.allowed b.U) (hw : Complex.exp u ∈ points d.inside)
    (l : Sheet) (hl0 : l.z = 0) (hl : l.«over» d.collar) (hU : b.U ≠ ⊤)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → Fld b.U) (ζ : Ω → ℝ) (hh : HasLawOn P h b.law) (hζ : HasLawOn P ζ (Measure.dirac 0)) :
    OffExit b p (Complex.exp u) v d l P h
      (fun x => d.read p (Complex.exp u) (v + ζ x) l (h x)) := by
  have hcgm : ∀ {α : Type} [MeasurableSpace α] (a s : α → ℝ), Measurable a → Measurable s →
      Measurable fun x => charGaussian (a x) (s x) := by
    intro α _ a s ha hs
    unfold charGaussian
    exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp ha).const_mul _).sub
      ((Complex.measurable_ofReal.comp hs).div_const _))
  set w := Complex.exp u with hwdef
  obtain ⟨hG, hm⟩ : Greenian b.U ∧ Harmonic (points b.U) b.m := by
    rcases hb.1 with ⟨hG, -, hm, -⟩ | ⟨htop, -⟩
    · exact ⟨hG, hm⟩
    · exact absurd htop hU
  have hc := hb.2.1
  have hk' : flowing p.q := ⟨hp.1, hk⟩
  have hper : 0 < period p.q := by
    have := chi_pos' hk'
    unfold period
    positivity
  have hw' : w ∈ points b.U := by
    refine collar_le hd ?_
    show w ∈ points d.collar
    rw [points_collar]
    have h1 : w ∈ points d.inside := hw
    rw [TravelDisk.inside, N28_2Fin.points_ball] at h1
    exact Metric.ball_subset_ball (by have := hd.1; linarith) h1
  -- the windows about the starting point
  set D := around b.U w with hDdef
  set m' : ℂ → ℝ := fun y => b.m (y + w) + v with hm'
  have hD : properData D m' := N30_2Around.properData_around v hG hU hc hm hw'
  obtain ⟨hPr, hO, hCO⟩ := travel_windows hd.1 hw
  have hOD : insideCompactly (around d.outer w) D := inside_around (outer_inside hd) w
  have hGr := spc_graph hk' (n28_3 p.q 0 0 hk' (by linarith [chi_pos' hk'])).2.2.1 d hPr hO hCO
  set G := d.graph p.q w with hGdef
  obtain ⟨θ, hθins, hθharm⟩ := exists_theta hd p l hl0 hl w
  obtain ⟨Q, n, g₀, rec, hQp, hQstd, hQsnd, hn, hg₀, hrec, hQae, hQint⟩ :=
    coupled hk' hD hPr hO hCO hOD hGr θ
  -- the path read from the translated field
  have hDU : ∀ y, y ∈ points D ↔ y + w ∈ points b.U := fun y => N25_1Fin.mem_around
  have hUD : ∀ y ∈ points b.U, y + -w ∈ points D := fun y hy =>
    (hDU _).2 (by rwa [neg_add_cancel_right])
  obtain ⟨Qb, hQb, hQbf, hback⟩ := move_back w v hUD fun y hy => (hDU y).1 hy
  set R : Curve → Curve := fun y => y.map (translate w) with hRdef
  set R' : Curve → Curve := fun z => z.map (translate (-w)) with hR'def
  have hR : Measurable R := N27_5Fin.measurable_tr w
  have hR' : Measurable R' := N27_5Fin.measurable_tr (-w)
  have hRR : ∀ y, R' (R y) = y := fun y =>
    N78_Mxd.map_cancel (N5_2.continuous_translate w) (N5_2.continuous_translate (-w))
      (fun z => by
        have := N27_4.translate_neg_cancel (-w) z
        rwa [neg_neg] at this) y
  set Y : ExitPair D → Curve := fun x =>
    G (reduceField (Seed.flow p.q 0 0).r (restrictField (around d.collar w) x.2)) with hYdef
  have hCD : around d.collar w ≤ D :=
    around_mono (collar_le hd) w
  have hred : Measurable fun g : Fld D =>
      G (reduceField (Seed.flow p.q 0 0).r (restrictField (around d.collar w) g)) :=
    hGr.1.comp ((N22_1Fin.measurable_reduceField _).comp (N2_3R.measurable_restrictField hCD))
  have hY : Measurable Y := hred.comp measurable_snd
  set Φ : Fld D → Curve := fun g =>
    R (G (reduceField (Seed.flow p.q 0 0).r (restrictField (around d.collar w) g))) with hΦ
  set Ψ : Fld D → Fld b.U := fun g => moveField b.U (-w) (-v) (g - regular D θ.1) with hΨ
  have hΦm : Measurable Φ := hR.comp hred
  have hΨm : Measurable Ψ := by
    refine (N25_1.measurable_moveField (-w) (-v) hUD).comp ?_
    simp only [sub_eq_add_neg]
    exact N25_2.measurable_add_fld _
  set T : Fld b.U → Fld D := fun g => moveField D w v g + regular D θ.1 with hT
  have hTm : Measurable T :=
    (N25_2.measurable_add_fld _).comp
      (N25_1.measurable_moveField w v fun y hy => (hDU y).1 hy)
  have hΨT : ∀ g, Ψ (T g) = g := by
    intro g
    show moveField b.U (-w) (-v) (moveField D w v g + regular D θ.1 - regular D θ.1) = g
    rw [add_sub_cancel_right]
    exact hback g
  -- the read path
  have hθc : Continuous θ.1 := θ.2.1.continuous
  have hins : ContinuousOn (l.insertion p) (points d.collar) := by
    have hlc : ContinuousOn l.log (points d.collar) := hl.1.continuousOn
    unfold Sheet.insertion
    fun_prop
  have hread : ∀ g : Fld b.U, d.read p w v l g = Φ (T g) := fun g =>
    read_eq (collar_le hd) p w v l hins θ.1 hθc hθins g
  have hζ0 : ∀ᵐ x ∂P, ζ x = 0 := by
    have h1 : ∀ᵐ y ∂P.map ζ, y = 0 := by
      rw [hζ.2]
      exact (ae_dirac_iff (measurableSet_singleton (0 : ℝ))).2 rfl
    exact ae_of_ae_map hζ.1 h1
  set Z : Ω → Curve := fun x => d.read p w (v + ζ x) l (h x) with hZdef
  have hZeq : ∀ᵐ x ∂P, Z x = Φ (T (h x)) := by
    filter_upwards [hζ0] with x hx
    rw [hZdef]
    dsimp only
    rw [hx, add_zero, hread]
  have hZ : AEMeasurable Z P :=
    ((hΦm.comp hTm).comp_aemeasurable hh.1).congr (hZeq.mono fun x hx => hx.symm)
  -- the joint law
  have hlawb : b.law = gffLaw b.U b.m := by
    unfold Background.law
    exact ite_eq_right hU
  have hTlaw : (P.map h).map T = Q.map Prod.snd := by
    have hmc : ContinuousOn b.m (points b.U) := fun y hy =>
      (hm y hy).1.continuousAt.continuousWithinAt
    rw [hh.2, hlawb, hQsnd, ← map_move hG.2 hD.1.2 w v
      (Set.ext fun y => hDU y) hmc, Measure.map_map (N25_2.measurable_add_fld _)
      (N25_1.measurable_moveField w v fun y hy => (hDU y).1 hy)]
    rfl
  have hpair : Measurable fun g : Fld D => (Ψ g, Φ g) := hΨm.prodMk hΦm
  have hlaw : P.map (fun x => (h x, Z x)) = Q.map fun x => (Ψ x.2, R (Y x)) := by
    have h1 : P.map (fun x => (h x, Z x)) = P.map ((fun g => (Ψ g, Φ g)) ∘ T ∘ h) := by
      refine Measure.map_congr ?_
      filter_upwards [hZeq] with x hx
      exact Prod.ext (hΨT _).symm hx
    have h2 : (fun x => (Ψ x.2, R (Y x))) = (fun g => (Ψ g, Φ g)) ∘ Prod.snd := rfl
    rw [h1, h2, ← Measure.map_map hpair measurable_snd, ← hTlaw, Measure.map_map hpair hTm]
    exact (AEMeasurable.map_map_of_aemeasurable (hpair.comp hTm).aemeasurable hh.1).symm
  have hlawZ : P.map Z = Q.map fun x => R (Y x) := by
    have h1 := congrArg (Measure.map Prod.snd) hlaw
    have hm2 : Measurable fun x : ExitPair D => (Ψ x.2, R (Y x)) :=
      (hΨm.comp measurable_snd).prodMk (hR.comp hY)
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hh.1.prodMk hZ),
      Measure.map_map measurable_snd hm2] at h1
    exact h1
  have transfer : ∀ q : Curve → Prop, (∀ᵐ x ∂Q, q (R (Y x))) → ∀ᵐ x ∂P, q (Z x) := by
    intro q hq
    have h1 := ae_map_of_ae' (f := fun x => R (Y x)) (hR.comp hY) hQstd
      (N24_2Fin.stdAe_std _) hq
    rw [← hlawZ] at h1
    exact ae_of_ae_map hZ h1
  -- the ray and the number of turns
  set e : Curve → PlaneRay := fun z => (rec (R' z)).2 with he
  have hem : Measurable e := measurable_snd.comp (hrec.comp hR')
  set κ := condDistrib n Y Q with hκ
  set f : ℤ → ℝ := fun k => (k : ℝ) * period p.q with hf
  have hfm : Measurable f := measurable_from_top
  set ν : Curve → Measure ℝ := fun z => (κ (R' z)).map f with hν
  have hνm : Measurable ν := (Measure.measurable_map f hfm).comp (κ.measurable.comp hR')
  set M : Curve × ℝ → Fld b.U := fun q => Ψ (g₀ (R' q.1, ⌊q.2 / period p.q⌋)) with hM
  have hMm : Measurable M :=
    hΨm.comp (hg₀.comp ((hR'.comp measurable_fst).prodMk
      (measurable_snd.div_const _).floor))
  have hMf : ∀ y k, M (R y, f k) = Ψ (g₀ (y, k)) := by
    intro y k
    simp only [hM, hf, hRR, mul_div_cancel_right₀ _ hper.ne', Int.floor_intCast]
  -- what holds on the coupling
  have key : ∀ᵐ x ∂Q,
      (let E := e (R (Y x));
        E.stoppedAt (around d.inside w) ∧ E.canonicalTo (E.exitTime (around d.inside w)) ∧
        E.hasBanks (Seed.flow p.q 0 0) (E.exitTime (around d.inside w)) ∧
        E.exitPath (around d.inside w) = (R (Y x)).map (translate (-w))) ∧
      (let E := e (R (Y x));
        let t := E.exitTime (around d.inside w);
        offGrounded b.m (offValues E p.q t w (l.insertion p) v (f (n x)))
          ((fun y => y + w) '' E.trace t) (points d.collar) (M (R (Y x), f (n x)))) ∧
      (∀ φ : Test b.U,
        greenCov (points b.U \ (fun y => y + w) ''
            (e (R (Y x))).trace ((e (R (Y x))).exitTime (around d.inside w))) φ φ
          = greenCov (points b.U \ (R (Y x)).finiteTrace) φ φ) ∧
      ∀ (φ : Test b.U) (φ' : Test D), (∀ y, φ' y = φ (y + w)) →
        greenCov (points D \ x.1.trace (x.1.exitTime (around d.inside w))) φ' φ'
          = greenCov (points b.U \ (R (Y x)).finiteTrace) φ φ := by
    filter_upwards [hQae] with x hx
    obtain ⟨hYx, hrecx, hidx, hadm, hpass, M₀, hgr, hform⟩ := hx
    set τ := x.1.exitTime (around d.inside w) with hτ
    have hYx' : Y x = x.1.exitPath (around d.inside w) := hYx
    have hE : e (R (Y x)) = x.1.addIndex (-n x) := by
      have h1 : e (R (Y x)) = x.1.noLift τ := by
        show (rec (R' (R (Y x)))).2 = _
        rw [hRR]
        exact congrArg Prod.snd hrecx
      have h2 : x.1.absolute τ = x.1 := hadm.1.2.2
      rw [h1, N26_1.noLift_eq_absolute_addIndex, h2, hidx]
    have hK : IsClosed (x.1.trace τ) :=
      N21_3.isClosed_trace x.1 τ hadm.tendsto hadm.continuous_η.continuousOn
    have hbanks : x.1.hasBanks (Seed.flow p.q 0 0) τ := hgr.1
    have hq0 : 0 < (Seed.flow p.q 0 0).q := hp.1
    have htr : (R (Y x)).finiteTrace = (fun y => y + w) '' x.1.trace τ := by
      rw [hYx']
      exact N25_1.finiteTrace_map_eq hadm.continuous_η hadm.tendsto w τ
    have hKw : IsClosed ((fun y => y + w) '' x.1.trace τ) :=
      (Homeomorph.addRight w).isClosedMap _ hK
    refine ⟨?_, ?_, fun φ => ?_, fun φ φ' hφ' => ?_⟩
    · show _ ∧ _ ∧ _ ∧ _
      rw [hE]
      refine ⟨N26_1.addIndex_stoppedAt hadm.1 _, ⟨N26_1Fin.geometricTo_addIndex _ _ hadm.2.1.1,
        N26_1Fin.passiveTo_addIndex _ _ hpass⟩,
        N26_1Fin.hasBanks_addIndex _ _ _ hq0 hbanks hK.isOpen_compl, ?_⟩
      show _ = R' (R (Y x))
      rw [hRR, hYx']
      rfl
    · show offGrounded b.m (offValues (e (R (Y x))) p.q
        ((e (R (Y x))).exitTime (around d.inside w)) w (l.insertion p) v (f (n x)))
        ((fun y => y + w) '' (e (R (Y x))).trace ((e (R (Y x))).exitTime (around d.inside w)))
        (points d.collar) (M (R (Y x), f (n x)))
      rw [hE]
      show offGrounded b.m (offValues (x.1.addIndex (-n x)) p.q τ w (l.insertion p) v (f (n x)))
        ((fun y => y + w) '' x.1.trace τ) (points d.collar) (M (R (Y x), f (n x)))
      rw [hMf]
      refine grounded_move w v hDU hK
        (InteractingSLE.GFF.zbAdmissible_mono (fun _ hw => hw.1) hD.1.2) hm hbanks.1 θ
        (fun y hy => ?_) (fun z hz => ?_)
        M₀ hgr.2 _ (fun φ φ' hφ' => ?_) (ins := l.insertion p)
      · have hyC : y ∈ points (around d.collar w) := N25_1Fin.mem_around.2 hy
        exact ⟨hθins y hyC, hθharm y hyC⟩
      · unfold offValues
        rw [N26_1Fin.mean_addIndex _ _ _ hq0 hbanks (show z - w ∈ x.1.outside τ from hz),
          N25_6Fin.flow_r hp.1]
        simp only [hf]
        push_cast
        ring
      · have hQbφ : Qb φ = φ' := DFunLike.ext _ _ fun y => by rw [hQb, hφ']
        show moveField b.U (-w) (-v) (g₀ (Y x, n x) - regular D θ.1) φ = _
        rw [hQbf, hQbφ]
        show g₀ (Y x, n x) φ' - regular D θ.1 φ' - v * ∫ y, φ y = _
        have h1 : g₀ (Y x, n x) φ' = M₀ φ'
            + greenCov (points D \ x.1.trace τ) (negLap θ.1) φ' := by
          rw [← N26_1Fin.coe_cmTestOn (U := D) θ]
          exact hform φ'
        rw [h1, N25_2.regular_apply (hθc.locallyIntegrable.locallyIntegrableOn _)]
    · rw [hE, htr]
      rfl
    · rw [htr]
      set A : Window := ⟨(b.U : Set ℂ) \ (fun y => y + w) '' x.1.trace τ,
        b.U.isOpen.sdiff hKw⟩ with hA
      set A' : Window := ⟨(D : Set ℂ) \ x.1.trace τ, D.isOpen.sdiff hK⟩ with hA'
      refine (greenCov_shift (U := b.U) (D := D) (A := A) (A' := A') w hDU sdiff_subset
        (fun y => ?_) φ' φ' φ φ (fun z => ?_) (fun z => ?_)).symm
      · show y ∈ points D \ x.1.trace τ ↔ y + w ∈ points b.U \ (fun y => y + w) '' x.1.trace τ
        rw [Set.mem_sdiff, Set.mem_sdiff, hDU y, (add_left_injective w).mem_set_image]
      · rw [hφ', sub_add_cancel]
      · rw [hφ', sub_add_cancel]
  -- the conclusions
  refine ⟨hZ, e, ν, M, hem.comp_aemeasurable hZ, hνm, hMm, ?_, ?_, ?_, fun φ _ => ?_⟩
  · exact transfer (fun z => let E := e z
      E.stoppedAt (around d.inside w) ∧ E.canonicalTo (E.exitTime (around d.inside w)) ∧
      E.hasBanks (Seed.flow p.q 0 0) (E.exitTime (around d.inside w)) ∧
      E.exitPath (around d.inside w) = z.map (translate (-w))) (key.mono fun x hx => hx.1)
  · refine ae_of_all _ fun x => ?_
    have h1 : IsProbabilityMeasure (ν (Z x)) := (Measure.isProbabilityMeasure_map_iff hfm.aemeasurable).2 inferInstance
    refine ⟨h1, fun _ => ?_, fun htop => absurd htop hU⟩
    have hs : MeasurableSet {c : ℝ | ∃ k : ℤ, c = k * period p.q} := by
      have : {c : ℝ | ∃ k : ℤ, c = k * period p.q} = range f := by
        ext c
        exact exists_congr fun k => eq_comm
      rw [this]
      exact (countable_range f).measurableSet
    exact (ae_map_iff hfm.aemeasurable hs).2 (ae_of_all _ fun k => ⟨k, rfl⟩)
  · set q4 : Curve → ℝ → Prop := fun z c =>
      offGrounded b.m (offValues (e z) p.q ((e z).exitTime (around d.inside w)) w (l.insertion p)
          v c) ((fun y => y + w) '' (e z).trace ((e z).exitTime (around d.inside w)))
        (points d.collar) (M (z, c)) with hq4
    have hpairY : Measurable fun x : ExitPair D => (Y x, n x) := hY.prodMk hn
    have h1 := ae_map_of_ae' (f := fun x => (Y x, n x)) hpairY hQstd (N24_2Fin.stdAe_std _)
      (p := fun s => q4 (R s.1) (f s.2)) (key.mono fun x hx => hx.2.1)
    rw [← compProd_map_condDistrib (μ := Q) hY.aemeasurable hn.aemeasurable] at h1
    have h2 := Measure.ae_ae_of_ae_compProd h1
    have h3 := ae_of_ae_map hY.aemeasurable h2
    have h4 := transfer (fun z => ∀ᵐ k ∂κ (R' z), q4 z (f k)) (h3.mono fun x hx => by
      rw [hRR]
      exact hx)
    filter_upwards [h4] with x hx
    exact ae_map_of_ae' (f := f) hfm (N24_2Fin.stdAe_std _) (N24_2Fin.stdAe_std _)
      (p := fun c => q4 (Z x) c) hx
  · -- the conditional characteristic function
    set V' : Curve → ℝ := fun z => greenCov (points b.U \ z.finiteTrace) φ φ with hV'
    have hV'm : Measurable V' := N26_1.measurable_greenCov_curve hG φ φ
    obtain ⟨φ', hφ'⟩ : ∃ φ' : Test D, ∀ y, φ' y = φ (y + w) := ⟨Qb φ, hQb φ⟩
    set F' : Curve → ℂ := fun z => ∫ k, charGaussian (Ψ (g₀ (R' z, k)) φ) (V' z) ∂κ (R' z)
      with hF'
    have happ : Measurable fun s : Curve × ℤ => Ψ (g₀ s) φ :=
      (measurable_distOn_apply φ).comp (hΨm.comp hg₀)
    have hint : Measurable fun s : Curve × ℤ => charGaussian (Ψ (g₀ (R' s.1, s.2)) φ) (V' s.1) := by
      have h1 : Measurable fun s : Curve × ℤ => Ψ (g₀ (R' s.1, s.2)) φ :=
        happ.comp ((hR'.comp measurable_fst).prodMk measurable_snd)
      have h2 : Measurable fun s : Curve × ℤ => V' s.1 := hV'm.comp measurable_fst
      exact hcgm _ _ h1 h2
    have hF'm : StronglyMeasurable F' :=
      StronglyMeasurable.integral_kernel_prod_right' (κ := κ.comap R' hR') hint.stronglyMeasurable
    have hV'nn : ∀ z, 0 ≤ V' z := by
      intro z
      have hz : IsClosed z.finiteTrace := N26_1.isClosed_finiteTrace z
      exact N26_1Fin.greenCov_nonneg hG.2 (A := ⟨(b.U : Set ℂ) \ z.finiteTrace,
        b.U.isOpen.sdiff hz⟩) sdiff_subset φ
    have hcg : ∀ a s : ℝ, 0 ≤ s → ‖charGaussian a s‖ ≤ 1 := by
      intro a s hs
      unfold charGaussian
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.2 ?_
      have : (Complex.I * (a : ℂ) - (s : ℂ) / 2).re = -(s / 2) := by
        simp [Complex.mul_re]
      rw [this]
      linarith
    have hF'b : ∀ z, ‖F' z‖ ≤ 1 := by
      intro z
      refine (norm_integral_le_of_norm_le_const (C := 1)
        (ae_of_all _ fun k => hcg _ _ (hV'nn z))).trans ?_
      simp
    -- the formula is `F'` almost everywhere
    have hV : ∀ᵐ x ∂P, greenCov (points b.U \ (fun y => y + w) ''
        (e (Z x)).trace ((e (Z x)).exitTime (around d.inside w))) φ φ = V' (Z x) :=
      transfer (fun z => greenCov (points b.U \ (fun y => y + w) ''
        (e z).trace ((e z).exitTime (around d.inside w))) φ φ = V' z)
        (key.mono fun x hx => hx.2.2.1 φ)
    have hgoal : (fun x => ∫ c, charGaussian (M (Z x, c) φ)
          (greenCov (points b.U \ (fun y => y + w) ''
            (e (Z x)).trace ((e (Z x)).exitTime (around d.inside w))) φ φ) ∂ν (Z x))
        =ᵐ[P] fun x => F' (Z x) := by
      filter_upwards [hV] with x hx
      rw [hx]
      have hmeas : Measurable fun c : ℝ => charGaussian (M (Z x, c) φ) (V' (Z x)) := by
        have h1 : Measurable fun c : ℝ => M (Z x, c) φ :=
          (measurable_distOn_apply φ).comp (hMm.comp measurable_prodMk_left)
        exact hcgm _ _ h1 measurable_const
      show ∫ c, charGaussian (M (Z x, c) φ) (V' (Z x)) ∂(κ (R' (Z x))).map f = _
      rw [integral_map hfm.aemeasurable hmeas.aestronglyMeasurable]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      simp only [hM, hf, mul_div_cancel_right₀ _ hper.ne', Int.floor_intCast]
    refine EventuallyEq.trans ?_ hgoal.symm
    have hle : readSigma P Z ≤ (inferInstance : MeasurableSpace Ω) := N21_3.readSigma_le P Z
    have hcism : AEStronglyMeasurable (fun x => cis (h x φ)) P := by
      have h1 : AEMeasurable (fun x => h x φ) P :=
        (measurable_distOn_apply φ).comp_aemeasurable hh.1
      have h2 : Measurable fun a : ℝ => cis a := by
        unfold cis
        fun_prop
      exact (h2.comp_aemeasurable h1).aestronglyMeasurable
    have hcis1 : ∀ a : ℝ, ‖cis a‖ ≤ 1 := by
      intro a
      unfold cis
      exact (Complex.norm_exp_ofReal_mul_I _).le
    have hFi : Integrable (fun x => cis (h x φ)) P :=
      Integrable.of_bound hcism 1 (ae_of_all _ fun x => hcis1 _)
    have hF'i : Integrable (fun x => F' (Z x)) P :=
      Integrable.of_bound (hF'm.measurable.comp_aemeasurable hZ).aestronglyMeasurable 1
        (ae_of_all _ fun x => hF'b _)
    have hF'r : AEStronglyMeasurable[readSigma P Z] (fun x => F' (Z x)) P := by
      set Z₀ := hZ.mk Z with hZ₀
      have h0 : Measurable[readSigma P Z] Z₀ := by
        intro B hB
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨hZ.measurable_mk hB, Z ⁻¹' B, ⟨B, hB, rfl⟩,
            hZ.ae_eq_mk.mono fun x hx => by
              show Z₀ x ∈ B ↔ Z x ∈ B
              rw [hx]⟩
      refine ⟨fun x => F' (Z₀ x), hF'm.comp_measurable h0, ?_⟩
      filter_upwards [hZ.ae_eq_mk] with x hx
      rw [hx]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hFi
      (fun s _ _ => hF'i.integrableOn) (fun s hs _ => ?_) hF'r).symm
    obtain ⟨C, hC, hsC⟩ := known_read (P := P) (F := Z) (A := s) ⟨s, hs, ae_of_all _ fun x => Iff.rfl⟩
    have hsC' : s =ᵐ[P] (Z ⁻¹' C : Set Ω) := by
      filter_upwards [hsC] with x hx
      exact propext hx
    rw [setIntegral_congr_set hsC', setIntegral_congr_set hsC']
    have hind : ∀ G' : Ω → ℂ, ∫ x in Z ⁻¹' C, G' x ∂P = ∫ x, C.indicator (fun _ => (1 : ℂ)) (Z x)
        * G' x ∂P := by
      intro G'
      rw [← integral_indicator₀ (hZ.nullMeasurableSet_preimage hC)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : Z x ∈ C
      · simp [hx]
      · simp [hx]
    rw [hind, hind]
    have hχ : Measurable fun z : Curve => C.indicator (fun _ => (1 : ℂ)) z :=
      measurable_const.indicator hC
    -- move both sides to the coupling
    have hL : ∫ x, C.indicator (fun _ => (1 : ℂ)) (Z x) * F' (Z x) ∂P
        = ∫ x, C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * F' (R (Y x)) ∂Q := by
      have hm1 : Measurable fun z : Curve => C.indicator (fun _ => (1 : ℂ)) z * F' z :=
        hχ.mul hF'm.measurable
      rw [← integral_map hZ hm1.aestronglyMeasurable, hlawZ,
        integral_map (φ := fun x => R (Y x)) (hR.comp hY).aemeasurable
          hm1.aestronglyMeasurable]
    have hRt : ∫ x, C.indicator (fun _ => (1 : ℂ)) (Z x) * cis (h x φ) ∂P
        = ∫ x, C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * cis (Ψ x.2 φ) ∂Q := by
      have hm1 : Measurable fun s : Fld b.U × Curve =>
          C.indicator (fun _ => (1 : ℂ)) s.2 * cis (s.1 φ) := by
        have h1 : Measurable fun s : Fld b.U × Curve => s.1 φ :=
          (measurable_distOn_apply φ).comp measurable_fst
        have h2 : Measurable fun s : Fld b.U × Curve => cis (s.1 φ) := by
          unfold cis
          fun_prop
        exact (hχ.comp measurable_snd).mul h2
      have h1 : ∫ s, C.indicator (fun _ => (1 : ℂ)) s.2 * cis (s.1 φ) ∂P.map (fun x => (h x, Z x))
          = ∫ x, C.indicator (fun _ => (1 : ℂ)) (Z x) * cis (h x φ) ∂P :=
        integral_map (hh.1.prodMk hZ) hm1.aestronglyMeasurable
      have h2 : ∫ s, C.indicator (fun _ => (1 : ℂ)) s.2 * cis (s.1 φ)
            ∂Q.map (fun x => (Ψ x.2, R (Y x)))
          = ∫ x, C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * cis (Ψ x.2 φ) ∂Q :=
        integral_map ((hΨm.comp measurable_snd).prodMk (hR.comp hY)).aemeasurable
          hm1.aestronglyMeasurable
      rw [← h1, hlaw, h2]
    rw [hL, hRt]
    -- the Gaussian identity on the coupling
    set k : ℝ := (∫ y, θ.1 y * φ' y) + v * ∫ y, φ y with hkdef
    have hΨφ : ∀ g : Fld D, Ψ g φ = g φ' - k := by
      intro g
      have hQbφ : Qb φ = φ' := DFunLike.ext _ _ fun y => by rw [hQb, hφ']
      show moveField b.U (-w) (-v) (g - regular D θ.1) φ = _
      rw [hQbf, hQbφ]
      show g φ' - regular D θ.1 φ' - v * ∫ y, φ y = _
      rw [N25_2.regular_apply (hθc.locallyIntegrable.locallyIntegrableOn _), hkdef]
      ring
    have hcis : ∀ a : ℝ, cis (a - k) = cis a * cis (-k) := by
      intro a
      unfold cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcgk : ∀ a s : ℝ, charGaussian (a - k) s = charGaussian a s * cis (-k) := by
      intro a s
      unfold charGaussian cis
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    set H : Curve × ℤ → ℂ := fun s => C.indicator (fun _ => (1 : ℂ)) (R s.1)
      * charGaussian (Ψ (g₀ s) φ) (V' (R s.1)) with hH
    have hHm : Measurable H := by
      have h1 : Measurable fun s : Curve × ℤ => V' (R s.1) := hV'm.comp (hR.comp measurable_fst)
      have h2 : Measurable fun s : Curve × ℤ => charGaussian (Ψ (g₀ s) φ) (V' (R s.1)) := by
        exact hcgm _ _ happ h1
      exact (hχ.comp (hR.comp measurable_fst)).mul h2
    have hHb : ∀ s, ‖H s‖ ≤ 1 := by
      intro s
      rw [hH]
      dsimp only
      rw [norm_mul]
      refine (mul_le_mul ?_ (hcg _ _ (hV'nn _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      by_cases hs : R s.1 ∈ C
      · simp [hs]
      · simp [hs]
    have hstep1 : ∫ x, C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * cis (Ψ x.2 φ) ∂Q
        = ∫ x, H (Y x, n x) ∂Q := by
      set B : Set Curve := R ⁻¹' C with hB
      have hBm : MeasurableSet B := hR hC
      have h1 := hQint φ' B hBm
      have hset : ∀ G' : ExitPair D → ℂ, ∫ x, C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * G' x ∂Q
          = ∫ x in Y ⁻¹' B, G' x ∂Q := by
        intro G'
        rw [← integral_indicator (hY hBm)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : R (Y x) ∈ C
        · have hx' : x ∈ Y ⁻¹' B := hx
          simp [hx, hx']
        · have hx' : x ∉ Y ⁻¹' B := hx
          simp [hx, hx']
      have h2 : ∫ x, C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * cis (Ψ x.2 φ) ∂Q
          = (∫ x in Y ⁻¹' B, cis (x.2 φ') ∂Q) * cis (-k) := by
        rw [hset (fun x => cis (Ψ x.2 φ)), ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show cis (Ψ x.2 φ) = cis (x.2 φ') * cis (-k)
        rw [hΨφ, hcis]
      rw [h2]
      change (∫ x in Y ⁻¹' B, cis (x.2 φ') ∂Q) = ∫ x in Y ⁻¹' B,
        charGaussian (g₀ (Y x, n x) φ')
          (greenCov (points D \ x.1.trace (x.1.exitTime (around d.inside w))) φ' φ') ∂Q at h1
      rw [h1, ← integral_mul_const]
      have h3 : ∫ x, H (Y x, n x) ∂Q = ∫ x in Y ⁻¹' B,
          charGaussian (Ψ (g₀ (Y x, n x)) φ) (V' (R (Y x))) ∂Q :=
        hset fun x => charGaussian (Ψ (g₀ (Y x, n x)) φ) (V' (R (Y x)))
      rw [h3]
      refine integral_congr_ae (ae_restrict_of_ae (key.mono fun x hx => ?_))
      show charGaussian (g₀ (Y x, n x) φ')
          (greenCov (points D \ x.1.trace (x.1.exitTime (around d.inside w))) φ' φ') * cis (-k)
        = charGaussian (Ψ (g₀ (Y x, n x)) φ) (V' (R (Y x)))
      rw [hΨφ, hcgk, hx.2.2.2 φ φ' hφ']
    have hHi : ∀ μ' : Measure (Curve × ℤ), IsFiniteMeasure μ' → Integrable H μ' := fun μ' _ =>
      Integrable.of_bound hHm.aestronglyMeasurable 1 (ae_of_all _ hHb)
    have hstep2 : ∫ x, H (Y x, n x) ∂Q
        = ∫ x, C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * F' (R (Y x)) ∂Q := by
      have hpairY : Measurable fun x : ExitPair D => (Y x, n x) := hY.prodMk hn
      rw [← integral_map hpairY.aemeasurable hHm.aestronglyMeasurable,
        ← compProd_map_condDistrib (μ := Q) hY.aemeasurable hn.aemeasurable,
        Measure.integral_compProd (hHi _ inferInstance)]
      have hm2 : Measurable fun y : Curve => C.indicator (fun _ => (1 : ℂ)) (R y) * F' (R y) :=
        (hχ.comp hR).mul (hF'm.measurable.comp hR)
      rw [integral_map hY.aemeasurable]
      · refine integral_congr_ae (ae_of_all _ fun x => ?_)
        show ∫ m, H (Y x, m) ∂κ (Y x)
          = C.indicator (fun _ => (1 : ℂ)) (R (Y x)) * F' (R (Y x))
        have h1 : F' (R (Y x)) = ∫ m, charGaussian (Ψ (g₀ (Y x, m)) φ) (V' (R (Y x))) ∂κ (Y x) := by
          simp only [hF', hRR]
        rw [h1, ← integral_const_mul]
      · refine (StronglyMeasurable.integral_kernel_prod_right' (κ := κ)
          hHm.stronglyMeasurable).aestronglyMeasurable
    rw [hstep1, hstep2]

end IGBlueprint.PrintedP5
