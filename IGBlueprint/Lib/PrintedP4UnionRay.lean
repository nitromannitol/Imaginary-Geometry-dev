import IGBlueprint.Lib.PrintedP4UnionLine
import IGBlueprint.Lib.N25_1Locality
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1LocalExits
import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N78_MriGra

/-!
# The interior flow line read from the field away from a set

`ray_read`: let `z` be a point of the half plane outside the closure of an open set `W`. Up to the
first time at which it hits the closure of `W`, the flow line from `z` is a function of the part of
the field away from `W`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1 (localExit localExitRead aroundComp CondIndepGivenKernel)
open IGBlueprint.Lib.N25_6Fin (posAt)

/-- A variable which is a function of the field and is conditionally independent of the field given
a part `L` of it is a function of that part. -/
theorem determined_of_given {Ω X Fa Fl Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Fa] [MeasurableSpace Fl] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (E : Ω → X) (h : Ω → Fa) (hh : Measurable h)
    (L : Fa → Fl) (hL : Measurable L) (Q : Kernel Fl Fa) [IsMarkovKernel Q]
    (hCI : CondIndepGivenKernel P E h L Q) (ψ : X → Y) (hψ : Measurable ψ) (φ : Fa → Y)
    (hφ : Measurable φ) (hae : ∀ᵐ x ∂P, ψ (E x) = φ (h x)) :
    ∃ R : Fl → Y, Measurable R ∧ ∀ᵐ x ∂P, ψ (E x) = R (L (h x)) := by
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real Y
  let B : ℚ → Set Y := fun q => e ⁻¹' Iic (q : ℝ)
  have hB : ∀ q, MeasurableSet (B q) := fun q => he.measurable measurableSet_Iic
  let p : ℚ → Fl → ℝ≥0∞ := fun q l => Q l (φ ⁻¹' B q)
  have hp : ∀ q, Measurable (p q) := fun q => Q.measurable_coe (hφ (hB q))
  have hp1 : ∀ q l, p q l ≤ 1 := fun q l => prob_le_one
  have key : ∀ q, ∀ᵐ x ∂P, p q (L (h x)) = (φ ⁻¹' B q).indicator 1 (h x) := by
    intro q
    set A := φ ⁻¹' B q with hA
    have hAm : MeasurableSet A := hφ (hB q)
    have hg : Measurable (A.indicator (1 : Fa → ℝ≥0∞)) := measurable_one.indicator hAm
    have hAh : MeasurableSet (h ⁻¹' A) := hh hAm
    have hpL : Measurable fun x => p q (L (h x)) := (hp q).comp (hL.comp hh)
    have hint : ∀ l, ∫⁻ T, A.indicator 1 T ∂Q l = p q l := fun l => lintegral_indicator_one hAm
    have htot : ∫⁻ x, p q (L (h x)) ∂P = P (h ⁻¹' A) := by
      have := hCI (fun _ => 1) _ measurable_const hg
      simp only [one_mul, hint] at this
      rw [← this, ← lintegral_indicator_one hAh]
      rfl
    have hon : ∫⁻ x, (h ⁻¹' A).indicator (fun x => p q (L (h x))) x ∂P = P (h ⁻¹' A) := by
      have := hCI ((ψ ⁻¹' B q).indicator 1) _ (measurable_one.indicator (hψ (hB q))) hg
      simp only [hint] at this
      have h1 : ∀ᵐ x ∂P, (ψ ⁻¹' B q).indicator (1 : X → ℝ≥0∞) (E x) =
          (h ⁻¹' A).indicator 1 x := by
        filter_upwards [hae] with x hx
        by_cases hxA : h x ∈ A
        · have : E x ∈ ψ ⁻¹' B q := by rw [mem_preimage, hx]; exact hxA
          rw [indicator_of_mem this, indicator_of_mem (show x ∈ h ⁻¹' A from hxA)]; rfl
        · have : E x ∉ ψ ⁻¹' B q := by rw [mem_preimage, hx]; exact hxA
          rw [indicator_of_notMem this, indicator_of_notMem (show x ∉ h ⁻¹' A from hxA)]
      have hl : ∫⁻ x, (ψ ⁻¹' B q).indicator 1 (E x) * A.indicator 1 (h x) ∂P = P (h ⁻¹' A) := by
        rw [← lintegral_indicator_one hAh]
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with x hx
        rw [hx]
        by_cases hxA : h x ∈ A
        · rw [indicator_of_mem hxA, indicator_of_mem (show x ∈ h ⁻¹' A from hxA)]; simp
        · rw [indicator_of_notMem hxA, indicator_of_notMem (show x ∉ h ⁻¹' A from hxA)]; simp
      rw [← hl, this]
      refine lintegral_congr_ae ?_
      filter_upwards [h1] with x hx
      rw [hx]
      by_cases hxA : x ∈ h ⁻¹' A
      · rw [indicator_of_mem hxA, indicator_of_mem hxA]; simp
      · rw [indicator_of_notMem hxA, indicator_of_notMem hxA]; simp
    have hfin : P (h ⁻¹' A) ≠ ⊤ := measure_ne_top _ _
    have e1 : (h ⁻¹' A).indicator (fun x => p q (L (h x))) =ᵐ[P]
        (h ⁻¹' A).indicator 1 := by
      refine ae_eq_of_ae_le_of_lintegral_le (.of_forall fun x => ?_) (by rw [hon]; exact hfin)
        (measurable_one.indicator hAh).aemeasurable (by rw [hon, lintegral_indicator_one hAh])
      exact indicator_le_indicator (hp1 q _)
    have e2 : (h ⁻¹' A).indicator (fun x => p q (L (h x))) =ᵐ[P] fun x => p q (L (h x)) := by
      refine ae_eq_of_ae_le_of_lintegral_le (.of_forall fun x => ?_) (by rw [hon]; exact hfin)
        hpL.aemeasurable (by rw [hon, htot])
      exact indicator_le_self _ _ x
    filter_upwards [e1, e2] with x h1 h2
    rw [← h2, h1]
    rfl
  let r : Fl → EReal := fun l => ⨅ q : ℚ, if p q l = 1 then ((q : ℝ) : EReal) else ⊤
  have hr : Measurable r := Measurable.iInf fun q =>
    Measurable.ite ((hp q) (measurableSet_singleton 1)) measurable_const measurable_const
  obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend measurable_id (fun _ => inferInstance)
  refine ⟨fun l => g (r l).toReal, hg.comp (measurable_ereal_toReal.comp hr), ?_⟩
  filter_upwards [hae, ae_all_iff.2 key] with x hx hk
  have hiff : ∀ q : ℚ, p q (L (h x)) = 1 ↔ e (φ (h x)) ≤ q := by
    intro q
    rw [hk q]
    by_cases hm : h x ∈ φ ⁻¹' B q
    · rw [indicator_of_mem hm]
      exact ⟨fun _ => hm, fun _ => rfl⟩
    · rw [indicator_of_notMem hm]
      exact ⟨fun h0 => absurd h0 zero_ne_one, fun h1 => absurd h1 hm⟩
  have hre : r (L (h x)) = (e (φ (h x)) : EReal) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · by_contra hlt
      obtain ⟨q, hq1, hq2⟩ := EReal.exists_rat_btwn_of_lt (not_le.1 hlt)
      have h1 : p q (L (h x)) = 1 := (hiff q).2 (EReal.coe_lt_coe_iff.1 hq1).le
      refine absurd (iInf_le (fun q : ℚ => if p q (L (h x)) = 1 then ((q : ℝ) : EReal) else ⊤) q)
        (not_le.2 ?_)
      simpa only [if_pos h1] using hq2
    · split_ifs with h1
      · exact EReal.coe_le_coe_iff.2 ((hiff q).1 h1)
      · exact le_top
  rw [hx]
  show φ (h x) = g (r (L (h x))).toReal
  rw [hre, EReal.toReal_coe]
  exact (congrFun hge (φ (h x))).symm

/-- A frozen ray has the tip of the ray at the earlier times. -/
theorem tipped_absolute {e : PlaneRay} {t τ : ℝ} (hg : e ∈ N22_1Fin.Good)
    (hb : Tendsto e.η atBot (𝓝 0)) (ht : e.atTip t) (hτ : t ≤ τ) :
    N27_1Fin.Tipped t (e.absolute τ) := by
  have htr : (e.absolute τ).trace t = e.trace t := by
    rw [N22_1.trace_absolute, min_eq_right hτ]
  have hinv : (e.absolute τ).inv t = e.inv t := by
    unfold PlaneRay.inv
    rw [htr]
  refine ⟨⟨hg.1.comp (continuous_const.min continuous_id),
    hg.2.1.comp (continuous_const.min continuous_id),
    hg.2.2.comp (continuous_const.min continuous_id)⟩, ?_, ?_⟩
  · refine hb.congr' ?_
    filter_upwards [eventually_le_atBot τ] with u hu
    show e.η u = e.η (min τ u)
    rw [min_eq_right hu]
  · have hw : (e.absolute τ).w t = e.w t := by
      show -fracTurn (e.U (min τ t)) = -fracTurn (e.U t)
      rw [min_eq_right hτ]
    have hη : (e.absolute τ).η t = e.η t := by
      show e.η (min τ t) = e.η t
      rw [min_eq_right hτ]
    unfold PlaneRay.atTip
    rw [htr, hinv, hw, hη]
    exact ht

/-- The exit of a sampled ray from a set around its seed, read from the stored rays. -/
theorem exit_facts {p : Seed} {V A : Window} {γ : Ray} (hR : N25_1Fin.Rg p V γ)
    (h0 : (0 : ℂ) ∈ points A) (hA : ∃ j, insideCompactly A (exhauster V j)) :
    ∃ τ : ℝ, (Ray.stop V A γ).exitTime A = τ ∧ posAt V γ τ ∉ points A ∧
      (∀ s < τ, posAt V γ s ∈ points A) ∧ posAt V γ τ ∈ closure (points A) ∧
      Ray.stop V A γ ∈ N22_1Fin.Good ∧ Ray.live V γ τ ∧
      ∀ t ≤ τ, Ray.live V γ t ∧ N27_1Fin.Tipped t (Ray.stop V A γ) ∧
        (Ray.stop V A γ).η t = posAt V γ t ∧ (Ray.stop V A γ).tipLog t = Ray.logPath V γ t := by
  set j₀ := sInf {j | insideCompactly A (exhauster V j)} with hj₀
  have hj : insideCompactly A (exhauster V j₀) := Nat.sInf_mem hA
  have hW := N28_2Fin.walks_of_rg hR
  have hc : Continuous (γ j₀).η := hW.continuous_η j₀
  have hbot : Tendsto (γ j₀).η atBot (𝓝 0) := (hW.geo j₀).1
  set S : Set ℝ := {s | (γ j₀).η s ∉ points A} with hS
  have hSc : IsClosed S := (A.isOpen.preimage hc).isClosed_compl
  have hend : Ray.endTime V γ j₀ ∈ S := fun h =>
    (hR.adm j₀).1.1 (hj.2 (subset_closure h))
  have hSb : BddBelow S := by
    have : ∀ᶠ s in atBot, (γ j₀).η s ∈ points A := hbot.eventually (A.isOpen.mem_nhds h0)
    obtain ⟨M, hM⟩ := eventually_atBot.1 this
    exact ⟨M, fun s hs => le_of_not_ge fun h => hs (hM s h)⟩
  set τ := sInf S with hτ
  have hτS : τ ∈ S := hSc.csInf_mem ⟨_, hend⟩ hSb
  have hτend : τ ≤ Ray.endTime V γ j₀ := csInf_le hSb hend
  have hin : ∀ s < τ, (γ j₀).η s ∈ points A := fun s hs => by
    by_contra h
    exact absurd (csInf_le hSb h) (not_le.2 hs)
  have hclos : (γ j₀).η τ ∈ closure (points A) := by
    refine (hc.continuousAt.continuousWithinAt (s := Iio τ)).mem_closure ?_ fun s hs => hin s hs
    rw [closure_Iio]; exact self_mem_Iic
  have he : Ray.stop V A γ = (γ j₀).absolute τ := rfl
  have hread : ∀ t ≤ τ, Ray.logPath V γ t = (γ j₀).tipLog t ∧ posAt V γ t = (γ j₀).η t :=
    fun t ht => hW.read (ht.trans hτend)
  have hgood : (γ j₀) ∈ N22_1Fin.Good := (hR.adm j₀).good
  have habs : (Ray.stop V A γ).η = fun s => (γ j₀).η (min τ s) := rfl
  have hex : (Ray.stop V A γ).exitTime A = τ := by
    have : {s | (Ray.stop V A γ).η s ∉ points A} = Ici τ := by
      ext s
      rw [habs]
      refine ⟨fun h => show τ ≤ s from le_of_not_gt fun hs => h ?_, fun hs => ?_⟩
      · show (γ j₀).η (min τ s) ∈ points A
        rw [min_eq_right hs.le]; exact hin s hs
      · show (γ j₀).η (min τ s) ∉ points A
        rw [min_eq_left (show τ ≤ s from hs)]; exact hτS
    show sInf {s | (Ray.stop V A γ).η s ∉ points A} = τ
    rw [this, csInf_Ici]
  have hlive : ∀ t ≤ τ, Ray.live V γ t := fun t ht => ⟨j₀, ht.trans hτend⟩
  have htip : ∀ t ≤ τ, N27_1Fin.Tipped t (Ray.stop V A γ) := fun t ht => by
    rw [he]
    exact tipped_absolute hgood hbot (((hW.geo j₀).2.2.2 t (ht.trans hτend)).2.1) ht
  refine ⟨τ, hex, ?_, ?_, ?_, ?_, hlive τ le_rfl, fun t ht => ⟨hlive t ht, htip t ht, ?_, ?_⟩⟩
  · rw [(hread τ le_rfl).2]; exact hτS
  · exact fun s hs => by rw [(hread s hs.le).2]; exact hin s hs
  · rw [(hread τ le_rfl).2]; exact hclos
  · exact (htip τ le_rfl).good
  · show (γ j₀).η (min τ t) = _
    rw [min_eq_right ht, (hread t ht).2]
  · rw [he, N29_1.tipLog_absolute ht, (hread t ht).1]

set_option maxHeartbeats 800000 in
/-- **The interior flow line up to its hit of the closure of `W`** is a function of the field away
from `W`: the time `T` of the hit (or the lifetime) and the lifted logarithm before it. -/
theorem ray_read {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h b.law) (u₀ : ℂ → ℝ) (z : ℂ) (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (W : TopologicalSpace.Opens ℂ) (hz : z ∈ QuantumZipper.H) (hzW : z ∉ closure (W : Set ℂ))
    (G : HField → HField)
    (hd : InteractingSLE.GFF.IsMarkovDecomposition W InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h u₀)
      (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P) :
    ∃ (T : HField → EReal) (L : HField → ℝ → ℂ), Measurable T ∧ Measurable (Function.uncurry L) ∧
      ∀ᵐ ω ∂P,
        (∀ t : ℝ, (t : EReal) < T (InteractingSLE.LocalSets.markovCompl G
              (InteractingSLE.WholeField.centredField h u₀ ω)) →
            Ray.live (around hWin z) (γ ω) t ∧
            Ray.logPath (around hWin z) (γ ω) t = L (InteractingSLE.LocalSets.markovCompl G
              (InteractingSLE.WholeField.centredField h u₀ ω)) t) ∧
        (∀ t : ℝ, T (InteractingSLE.LocalSets.markovCompl G
              (InteractingSLE.WholeField.centredField h u₀ ω)) ≤ t →
            Ray.live (around hWin z) (γ ω) t →
            ∃ τ : ℝ, (τ : EReal) = T (InteractingSLE.LocalSets.markovCompl G
                (InteractingSLE.WholeField.centredField h u₀ ω)) ∧
              Ray.live (around hWin z) (γ ω) τ ∧
              Complex.exp (Ray.logPath (around hWin z) (γ ω) τ) + z ∈ closure (W : Set ℂ)) := by
  set V : Window := around hWin z with hV
  set W' : Window := InteractingSLE.GFF.outsideOpens W InteractingSLE.upperHalfPlaneOpens with hW'
  have hW'H : W' ≤ hWin := InteractingSLE.GFF.outsideOpens_le _ _
  have hzW' : z ∈ points W' := ⟨hz, hzW⟩
  set O : Window := aroundComp W' z with hO
  set Vk : ℕ → Window := fun k => exhauster O k with hVk
  have hOx : Exhausts O Vk := IGBlueprint.Lib.N25_1.exhausts_aroundComp hzW'
  set p : Seed := .flow k 0 0 with hpdef
  have hp : p.good := PlaneTurn.flow_good hk
  obtain ⟨-, htop, hconn, -⟩ := N43_1Fin.half_greenian
  have hfits : (Background.proper hWin b.mean).fits p := N43_1Fin.half_fits hb
  have hprop : properData V (fun w => b.mean (w + z) + θ * p.σ) :=
    IGBlueprint.Lib.N25_1.properData_around (b := .proper hWin b.mean) hfits.1 hconn htop hz (θ * p.σ)
  -- the ray is a function of the field
  obtain ⟨-, -, hs⟩ := id hγ
  have hs' : HasLawOn P (fun x => (γ x, moveField V z (θ * p.σ) (h x)))
      (maximal p V fun w => b.mean (w + z) + θ * p.σ) := by
    have hs' := (ite_eq_right htop ▸ hs : HasLawOn P _ _)
    exact hs'
  obtain ⟨F, hF, -, hFx⟩ := N78_Mri.exists_ray hk hprop
  have hFγ : ∀ᵐ ω ∂P, F (moveField V z (θ * p.σ) (h ω)) = γ ω := by
    rw [← hs'.2] at hFx
    exact ae_of_ae_map hs'.1 hFx
  have hrg : ∀ᵐ ω ∂P, N25_1Fin.Rg p V (γ ω) := by
    have h1 := N78_Mri.maximal_rg hk hprop
    rw [← hs'.2] at h1
    filter_upwards [ae_of_ae_map hs'.1 h1] with ω h2
    simpa only [N25_6Fin.around_zero] using h2
  have hfine := N28_2Fin.ae_fine IGBlueprint.n22_1 IGBlueprint.n23_1 hp hk.2 hfits hγ
  -- the local exits are functions of the field away from `W`
  have hlaw' : HasLawOn P h (Background.proper hWin b.mean).law := by
    have e : (Background.proper hWin b.mean).law = b.law := if_neg htop
    rw [e]; exact hlaw
  have hVex : Exhausts V (exhauster V) := N25_6Fin.exhausts_spec IGBlueprint.n22_1 hp hprop
  set h' : Ω → HField := hlaw'.1.mk h with hh'
  have hh'm : Measurable h' := hlaw'.1.measurable_mk
  set Lr : HField → Fld W' := fun T => restrictField W' T with hLr
  have hLrm : Measurable Lr := N2_3R.measurable_restrictField hW'H
  have hmove : Measurable (moveField (U := hWin) V z (θ * p.σ)) :=
    IGBlueprint.Lib.N25_1.measurable_moveField z (θ * p.σ) fun w hw => by
      rw [hV, N25_6Fin.points_around htop] at hw
      exact hw
  have key : ∀ k : ℕ, ∃ R : Fld W' → N22_1Fin.RayPath, Measurable R ∧
      ∀ᵐ ω ∂P, N22_1Fin.rayCode (localExit hWin W' z (γ ω) k) = R (Lr (h' ω)) := by
    intro k
    have hCI := IGBlueprint.Lib.N25_1.condIndep_localExit (b := .proper hWin b.mean) (p := p)
      (W := W') (z₀ := z) IGBlueprint.Lib.N25_1.n22_1_hyp hp hfits hlaw' hγ hW'H hzW' hVex k
    have hE : (fun x => localExit hWin W' z (Ray.addIndex (γ x)
        (IGBlueprint.Lib.N25_1.pinShift (.proper hWin b.mean) p.r W' (hlaw'.1.mk h x))) k) =
        fun x => localExit hWin W' z (γ x) k := by
      funext x
      have e : IGBlueprint.Lib.N25_1.pinShift (.proper hWin b.mean) p.r W' (hlaw'.1.mk h x) = 0 :=
        if_neg htop
      rw [e, IGBlueprint.Lib.N25_1.addIndex_zero]
    change CondIndepGivenKernel P (fun x => localExit hWin W' z (Ray.addIndex (γ x)
        (IGBlueprint.Lib.N25_1.pinShift (.proper hWin b.mean) p.r W' (hlaw'.1.mk h x))) k)
      h' Lr (condDistrib h' (Lr ∘ h') P) at hCI
    rw [hE] at hCI
    have hφ : Measurable fun T : HField =>
        N22_1Fin.rayCode (localExitRead hWin W' z 0 (F (moveField V z (θ * p.σ) T)) k) :=
      N22_1Fin.measurable_rayCode.comp ((measurable_pi_apply k).comp
        (IGBlueprint.Lib.N25_1.measurable_localExitRead hWin W' z measurable_const (hF.comp hmove)))
    refine determined_of_given P (fun x => localExit hWin W' z (γ x) k) h' hh'm Lr hLrm _ hCI
      N22_1Fin.rayCode N22_1Fin.measurable_rayCode _ hφ ?_
    filter_upwards [hlaw'.1.ae_eq_mk, hFγ, hrg] with ω h1 h2 h3
    have hc : ∀ m, γ ω m ∈ N20_0.planeCont := fun m => by
      have hg := (h3.adm m).good
      exact ⟨⟨hg.1, hg.2.1⟩, hg.2.2⟩
    show _ = N22_1Fin.rayCode (localExitRead hWin W' z 0 (F (moveField V z (θ * p.σ) (h' ω))) k)
    rw [show h' ω = h ω from h1.symm, h2,
      IGBlueprint.Lib.N25_1.localExitRead_eq hWin W' z 0 hc, IGBlueprint.Lib.N25_1.addIndex_zero]
  choose R hR hRe using key
  set Φ : HField → Fld W' := fun Y =>
    restrictField W' (Y + SupercriticalConformalCovariance.GM24.smoothDist InteractingSLE.upperHalfPlaneOpens u₀) with hΦ
  have hΦm : Measurable Φ := by
    refine (N2_3R.measurable_restrictField hW'H).comp ?_
    refine LQGMetric.measurable_distOn_iff.2 fun ψ => ?_
    exact (LQGMetric.measurable_distOn_apply ψ).add_const _
  set ek : ℕ → HField → PlaneRay := fun k Y => N22_1Fin.rayDecode (R k (Φ Y)) with hek
  have hekm : ∀ k, Measurable (ek k) := fun k =>
    N22_1Fin.measurable_rayDecode.comp ((hR k).comp hΦm)
  set τ : ℕ → HField → ℝ := fun k Y => (N20_0.planeContinuous (ek k Y)).exitTime (Vk k) with hτ
  have hτm : ∀ k, Measurable (τ k) := fun k => (N22_1.measurable_exitTime_version (Vk k)).comp (hekm k)
  obtain ⟨T, hT⟩ : ∃ T : HField → EReal, T = fun Y => ⨆ k, ((τ k Y : ℝ) : EReal) := ⟨_, rfl⟩
  have hTm : Measurable T := hT ▸ Measurable.iSup fun k => measurable_coe_real_ereal.comp (hτm k)
  choose M hM hMe using N27_1Fin.exists_tip_read
  obtain ⟨L₀, hL₀⟩ : ∃ L₀ : HField → ℝ → ℂ, L₀ = fun Y t => limUnder atTop fun k => M t (ek k Y) := ⟨_, rfl⟩
  have hL₀m : ∀ t, Measurable fun Y => L₀ Y t := fun t => by
    subst hL₀
    exact (StronglyMeasurable.limUnder (l := atTop) fun k =>
      ((hM t).comp (hekm k)).stronglyMeasurable).measurable
  obtain ⟨dy, hdy⟩ : ∃ dy : ℕ → ℝ → ℝ, dy = fun n t => (⌊t * 2 ^ n⌋ : ℝ) / 2 ^ n := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : HField → ℝ → ℂ, L = fun Y t => limUnder atTop fun n => L₀ Y (dy n t) := ⟨_, rfl⟩
  have hLm : Measurable (Function.uncurry L) := by
    rw [hL, hdy]
    refine (StronglyMeasurable.limUnder (l := atTop) fun n => Measurable.stronglyMeasurable ?_).measurable
    have h1 : Measurable fun q : HField × ℤ => L₀ q.1 ((q.2 : ℝ) / 2 ^ n) :=
      measurable_from_prod_countable_left fun j => hL₀m ((j : ℝ) / 2 ^ n)
    exact h1.comp (measurable_fst.prodMk (Int.measurable_floor.comp (measurable_snd.mul_const _)))
  refine ⟨T, L, hTm, hLm, ?_⟩
  have hrestr : ∀ᵐ ω ∂P, Lr (h' ω) = Φ (InteractingSLE.LocalSets.markovCompl G
      (InteractingSLE.WholeField.centredField h u₀ ω)) := by
    filter_upwards [hlaw'.1.ae_eq_mk, hd.ae_restrictDist_outside_eq_zero] with ω h1 h2
    rw [show h' ω = h ω from h1.symm]
    set h₀ := InteractingSLE.WholeField.centredField h u₀ ω with hh₀
    have e : h ω = InteractingSLE.LocalSets.markovCompl G h₀ +
        SupercriticalConformalCovariance.GM24.smoothDist InteractingSLE.upperHalfPlaneOpens u₀ + G h₀ := by
      have : h ω = h₀ + SupercriticalConformalCovariance.GM24.smoothDist InteractingSLE.upperHalfPlaneOpens u₀ :=
        (sub_add_cancel _ _).symm
      have e2 : InteractingSLE.LocalSets.markovCompl G h₀ = h₀ - G h₀ := rfl
      rw [this, e2]
      abel
    have h0 : restrictField W' (G h₀) = 0 := by
      rw [N25_2.restrictField_eq hW'H]
      exact h2
    show restrictField W' (h ω) = restrictField W' _
    conv_lhs => rw [e]
    rw [N25_2.restrictField_eq hW'H, N25_2.restrictDist_add, ← N25_2.restrictField_eq hW'H (G h₀), h0,
      add_zero, ← N25_2.restrictField_eq hW'H]
  filter_upwards [ae_all_iff.2 hRe, hrestr, hrg, hfine] with ω hRω hres hrgω hfω
  set Y := InteractingSLE.LocalSets.markovCompl G
    (InteractingSLE.WholeField.centredField h u₀ ω) with hY
  have hWk := hfω.walks
  have hsub : points O ⊆ points V :=
    (IGBlueprint.Lib.N25_1.aroundComp_le W' z).trans (IGBlueprint.Lib.N25_1.around_subset hW'H z)
  have hex : ∀ k, ∃ j, insideCompactly (Vk k) (exhauster V j) := fun k =>
    IGBlueprint.Lib.N25_1.exists_inside_of_exhausts hVex hOx hsub k
  choose σ hσ hout hbefore hclos hgood hlive hrd using fun k =>
    exit_facts (A := Vk k) hrgω (hOx.1 k).1.1 (hex k)
  have heq : ∀ k, ek k Y = Ray.stop V (Vk k) (γ ω) := by
    intro k
    have h1 : localExit hWin W' z (γ ω) k = Ray.stop V (Vk k) (γ ω) := if_pos hzW'
    show N22_1Fin.rayDecode (R k (Φ Y)) = _
    rw [← hres, ← hRω k, h1, N22_1Fin.rayDecode_rayCode (hgood k)]
  have hτσ : ∀ k, τ k Y = σ k := by
    intro k
    have h1 : N20_0.planeContinuous (ek k Y) = ek k Y := by
      refine if_pos ?_
      rw [heq k]
      exact ⟨⟨(hgood k).1, (hgood k).2.1⟩, (hgood k).2.2⟩
    show (N20_0.planeContinuous (ek k Y)).exitTime (Vk k) = _
    rw [h1, heq k, hσ k]
  have hTσ : T Y = ⨆ k, ((σ k : ℝ) : EReal) := by
    rw [hT]
    exact iSup_congr fun k => by rw [hτσ k]
  have hVkm : Monotone fun k => points (Vk k) := monotone_nat_of_le_succ fun k =>
    subset_closure.trans (hOx.1 k).2.2
  have hσm : Monotone σ := monotone_nat_of_le_succ fun k => by
    refine le_of_not_gt fun hlt => ?_
    exact hout (k + 1) (hVkm (Nat.le_succ k) (hbefore k _ hlt))
  have hread : ∀ t : ℝ, (t : EReal) < T Y → Ray.live V (γ ω) t ∧ Ray.logPath V (γ ω) t = L₀ Y t := by
    intro t ht
    rw [hTσ, lt_iSup_iff] at ht
    obtain ⟨k₀, hk₀⟩ := ht
    rw [EReal.coe_lt_coe_iff] at hk₀
    have hlv : Ray.live V (γ ω) t := (hrd k₀ t hk₀.le).1
    refine ⟨hlv, ?_⟩
    have h1 : ∀ᶠ k in atTop, M t (ek k Y) = Ray.logPath V (γ ω) t := by
      filter_upwards [eventually_ge_atTop k₀] with k hk
      obtain ⟨-, htp, hη, hlog⟩ := hrd k t (hk₀.le.trans (hσm hk))
      rw [heq k, hMe t _ htp (by rw [hη]; exact hfω.ne_zero hlv), hlog]
    rw [hL₀]
    exact ((tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)).limUnder_eq).symm
  refine ⟨fun t ht => ?_, fun t ht hlv => ?_⟩
  · have hlv := (hread t ht).1
    refine ⟨hlv, ?_⟩
    have hd0 : ∀ n, dy n t ≤ t := fun n => by
      simp only [hdy]
      rw [div_le_iff₀ (by positivity)]
      exact Int.floor_le _
    have hdt : Tendsto (fun n => dy n t) atTop (𝓝 t) := by
      have h1 : ∀ n, t - (1 / 2 : ℝ) ^ n ≤ dy n t := fun n => by
        simp only [hdy]
        rw [le_div_iff₀ (by positivity), sub_mul, one_div_pow, one_div_mul_cancel (by positivity)]
        linarith [(Int.lt_floor_add_one (t * 2 ^ n)).le]
      have h2 : Tendsto (fun n : ℕ => t - (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).const_sub t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds h1 hd0
    have hcl := (hWk.continuousAt_logPath hlv (hfω.ne_zero hlv)).tendsto.comp hdt
    have h3 : ∀ n, L₀ Y (dy n t) = Ray.logPath V (γ ω) (dy n t) := fun n =>
      ((hread _ ((EReal.coe_le_coe_iff.2 (hd0 n)).trans_lt ht)).2).symm
    rw [hL]
    exact ((hcl.congr fun n => (h3 n).symm).limUnder_eq).symm
  · have hσt : ∀ k, σ k ≤ t := fun k => by
      have h1 : ((σ k : ℝ) : EReal) ≤ t :=
        (le_iSup (fun k => ((σ k : ℝ) : EReal)) k).trans (hTσ ▸ ht)
      exact EReal.coe_le_coe_iff.1 h1
    have hbdd : BddAbove (range σ) := ⟨t, by rintro _ ⟨k, rfl⟩; exact hσt k⟩
    set s := ⨆ k, σ k with hs
    have hlim : Tendsto σ atTop (𝓝 s) := tendsto_atTop_ciSup hσm hbdd
    have hsT : (s : EReal) = T Y := by
      rw [hTσ]
      exact tendsto_nhds_unique ((continuous_coe_real_ereal.tendsto s).comp hlim)
        (tendsto_atTop_iSup fun _ _ hab => EReal.coe_le_coe_iff.2 (hσm hab))
    have hst : s ≤ t := ciSup_le hσt
    have hls : Ray.live V (γ ω) s := by
      obtain ⟨n, hn⟩ := hlv
      exact ⟨n, hst.trans hn⟩
    refine ⟨s, hsT, hls, ?_⟩
    have hposlim : Tendsto (fun k => posAt V (γ ω) (σ k)) atTop (𝓝 (posAt V (γ ω) s)) :=
      (hWk.continuousAt_pos hls).tendsto.comp hlim
    have hinO : ∀ k, posAt V (γ ω) (σ k) ∈ points O := fun k =>
      (hOx.1 k).1.2.2.2 (hclos k)
    have hcl : posAt V (γ ω) s ∈ closure (points O) :=
      mem_closure_of_tendsto hposlim (.of_forall hinO)
    have hnot : posAt V (γ ω) s ∉ points O := by
      intro hm
      rw [← hOx.2, mem_iUnion] at hm
      obtain ⟨m, hm⟩ := hm
      obtain ⟨k, h1, h2⟩ := ((hposlim.eventually ((Vk m).isOpen.mem_nhds hm)).and
        (eventually_ge_atTop m)).exists
      exact hout k (hVkm h2 h1)
    have hmemV : posAt V (γ ω) s ∈ points V := hWk.pos_mem hls
    have hH : posAt V (γ ω) s + z ∈ points hWin := by
      rw [hV, N25_6Fin.points_around htop] at hmemV
      exact hmemV
    have hcW : posAt V (γ ω) s + z ∈ closure (W : Set ℂ) := by
      by_contra hc
      have hW'top : W' ≠ ⊤ := fun e => htop (top_le_iff.1 (e ▸ hW'H))
      have hX : posAt V (γ ω) s ∈ points (around W' z) := by
        rw [N25_6Fin.points_around hW'top]
        exact ⟨hH, hc⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (around W' z).isOpen _ hX
      obtain ⟨y, hyO, hyd⟩ := Metric.mem_closure_iff.1 hcl r hr
      have hyb : y ∈ Metric.ball (posAt V (γ ω) s) r := by rwa [Metric.mem_ball']
      have h1 : Metric.ball (posAt V (γ ω) s) r ⊆ connectedComponentIn (points (around W' z)) y :=
        (convex_ball _ _).isPreconnected.subset_connectedComponentIn hyb hball
      have h2 : connectedComponentIn (points (around W' z)) 0 =
          connectedComponentIn (points (around W' z)) y := connectedComponentIn_eq hyO
      refine hnot ?_
      show posAt V (γ ω) s ∈ connectedComponentIn (points (around W' z)) 0
      rw [h2]
      exact h1 (Metric.mem_ball_self hr)
    have e : Complex.exp (Ray.logPath V (γ ω) s) = posAt V (γ ω) s :=
      hWk.exp_logPath hls (hfω.ne_zero hls)
    rw [e]
    exact hcW

/-- **The recorded past of the interior line** is a function of the field away from `W`, at every
time up to which the line has not met the closure of `W`. -/
theorem ray_past_read {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (k θ : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hlaw : HasLawOn P h b.law) (u₀ : ℂ → ℝ) (z : ℂ) (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ)
    (W : TopologicalSpace.Opens ℂ) (hz : z ∈ QuantumZipper.H) (hzW : z ∉ closure (W : Set ℂ))
    (G : HField → HField)
    (hd : InteractingSLE.GFF.IsMarkovDecomposition W InteractingSLE.upperHalfPlaneOpens
      (InteractingSLE.WholeField.centredField h u₀)
      (fun ω => G (InteractingSLE.WholeField.centredField h u₀ ω)) P) :
    ∃ (T : HField → EReal) (R : HField × ℝ → (ℚ → ℂ)), Measurable T ∧ Measurable R ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ,
        (∀ s ≤ t, Ray.live (around hWin z) (γ ω) s →
          Complex.exp (Ray.logPath (around hWin z) (γ ω) s) + z ∉ closure (W : Set ℂ)) →
        R (InteractingSLE.LocalSets.markovCompl G
            (InteractingSLE.WholeField.centredField h u₀ ω), t) = rayPast z γ k θ t ω ∧
        (Ray.live (around hWin z) (γ ω) t → (t : EReal) < T (InteractingSLE.LocalSets.markovCompl G
            (InteractingSLE.WholeField.centredField h u₀ ω))) := by
  obtain ⟨T, L, hT, hL, H⟩ := ray_read P k θ hk b hb h hlaw u₀ z γ hγ W hz hzW G hd
  refine ⟨T, fun x q => if ((min (q : ℝ) x.2 : ℝ) : EReal) < T x.1 then L x.1 (min (q : ℝ) x.2) else 0,
    hT, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun q => ?_
    have hm : Measurable fun x : HField × ℝ => min (q : ℝ) x.2 := measurable_const.min measurable_snd
    exact Measurable.ite (measurableSet_lt (measurable_coe_real_ereal.comp hm) (hT.comp measurable_fst))
      (hL.comp (measurable_fst.prodMk hm)) measurable_const
  · filter_upwards [H] with ω hω t ht
    set Y := InteractingSLE.LocalSets.markovCompl G
      (InteractingSLE.WholeField.centredField h u₀ ω) with hY
    have before : ∀ s ≤ t, Ray.live (around hWin z) (γ ω) s → (s : EReal) < T Y := by
      intro s hs hlv
      by_contra hc
      obtain ⟨τ, hτ, hτl, hτW⟩ := hω.2 s (not_lt.1 hc) hlv
      have : τ ≤ s := EReal.coe_le_coe_iff.1 (hτ ▸ not_lt.1 hc)
      exact ht τ (this.trans hs) hτl hτW
    refine ⟨funext fun q => ?_, before t le_rfl⟩
    have hmin : min (q : ℝ) t ≤ t := min_le_right _ _
    change (if ((min (q : ℝ) t : ℝ) : EReal) < T Y then L Y (min (q : ℝ) t) else 0) =
      if Ray.live (around hWin z) (γ ω) (min (q : ℝ) t) then
        Ray.logPath (around hWin z) (γ ω) (min (q : ℝ) t) else 0
    by_cases hlv : Ray.live (around hWin z) (γ ω) (min (q : ℝ) t)
    · have h1 := before _ hmin hlv
      rw [if_pos h1, if_pos hlv, (hω.1 _ h1).2]
    · rw [if_neg hlv, if_neg fun h1 => hlv (hω.1 _ h1).1]

end IGBlueprint.PrintedIV
