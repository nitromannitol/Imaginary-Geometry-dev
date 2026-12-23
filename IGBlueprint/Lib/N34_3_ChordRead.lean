import IGBlueprint.Lib.N34_3_LensShift
import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N3_2FullBranch
import IGBlueprint.Lib.N27_3_SlitCaps
import IGBlueprint.Lib.N30_2Cpl
import IGBlueprint.Lib.CurvePartClock
import IGBlueprint.Lib.N29_1

/-! Node 34.3, noise step: the chord of a lens along a ray reads the log path of
the ray up to a change of clock, and the exit paths of a ray do not depend on its
clock. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_3

/-- The clock of the unit interval. -/
def sig (t : ℝ) : unitInterval :=
  ⟨Real.exp t / (1 + Real.exp t), by positivity,
    (div_le_one (by positivity)).2 (by linarith [Real.exp_pos t])⟩

lemma sig_pos (t : ℝ) : 0 < (sig t : ℝ) := by
  show 0 < Real.exp t / (1 + Real.exp t)
  positivity

lemma sig_lt_one (t : ℝ) : (sig t : ℝ) < 1 :=
  (div_lt_one (by positivity)).2 (by linarith [Real.exp_pos t])

lemma continuous_sig : Continuous sig :=
  Continuous.subtype_mk (Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
    fun t => (by positivity : (1:ℝ) + Real.exp t ≠ 0)) _

lemma strictMono_sig : StrictMono sig := fun a b h => by
  show Real.exp a / (1 + Real.exp a) < Real.exp b / (1 + Real.exp b)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have := Real.exp_lt_exp.2 h
  nlinarith

lemma logit_sig (t : ℝ) : logit (sig t : ℝ) = t := by
  have h : (sig t : ℝ) / (1 - (sig t : ℝ)) = Real.exp t := by
    show Real.exp t / (1 + Real.exp t) / (1 - Real.exp t / (1 + Real.exp t)) = Real.exp t
    have : (1:ℝ) + Real.exp t ≠ 0 := by positivity
    have e : 1 - Real.exp t / (1 + Real.exp t) = 1 / (1 + Real.exp t) := by
      field_simp
      ring
    rw [e]
    field_simp
  unfold logit
  rw [h, Real.log_exp]

lemma sig_logit {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : (sig (logit u) : ℝ) = u := by
  have h2 : 0 < 1 - u := by linarith
  show Real.exp (Real.log (u / (1 - u))) / (1 + Real.exp (Real.log (u / (1 - u)))) = u
  rw [Real.exp_log (div_pos h0 h2)]
  field_simp
  ring

lemma continuousOn_logit : ContinuousOn logit (Ioo 0 1) := by
  intro u hu
  have h2 : 0 < 1 - u := by linarith [hu.2]
  exact ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2.ne').log
    (div_pos hu.1 h2).ne').continuousWithinAt

lemma strictMonoOn_logit : StrictMonoOn logit (Ioo 0 1) := fun a ha b hb h => by
  have ha2 : 0 < 1 - a := by linarith [ha.2]
  have hb2 : 0 < 1 - b := by linarith [hb.2]
  refine Real.log_lt_log (div_pos ha.1 ha2) ?_
  rw [div_lt_div_iff₀ ha2 hb2]
  nlinarith

/-- A change of clock of the unit interval, read on the line. -/
lemma logit_clock {φ : unitInterval → unitInterval} (hc : Continuous φ) (hm : StrictMono φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hs : Function.Surjective φ) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧ Function.Surjective τ ∧
      ∀ t, τ t = logit (φ (sig t) : ℝ) ∧ (φ (sig t) : ℝ) ∈ Ioo (0:ℝ) 1 := by
  have hI : ∀ t, (φ (sig t) : ℝ) ∈ Ioo (0:ℝ) 1 := fun t => by
    have a : φ 0 < φ (sig t) := hm (show (0:unitInterval) < sig t from sig_pos t)
    have b : φ (sig t) < φ 1 := hm (show sig t < (1:unitInterval) from sig_lt_one t)
    rw [h0] at a
    rw [h1] at b
    exact ⟨a, b⟩
  refine ⟨fun t => logit (φ (sig t) : ℝ), ?_, ?_, ?_, fun t => ⟨rfl, hI t⟩⟩
  · exact continuousOn_logit.comp_continuous
      (continuous_subtype_val.comp (hc.comp continuous_sig)) hI
  · exact fun a b h => strictMonoOn_logit (hI a) (hI b) (hm (strictMono_sig h))
  · intro r
    obtain ⟨s, hs⟩ := hs (sig r)
    have hs0 : s ≠ 0 := fun h => by
      rw [h, h0] at hs
      exact absurd (congrArg Subtype.val hs) (sig_pos r).ne
    have hs1 : s ≠ 1 := fun h => by
      rw [h, h1] at hs
      exact absurd (congrArg Subtype.val hs) (sig_lt_one r).ne'
    have p0 : (0:ℝ) < s := lt_of_le_of_ne s.2.1 fun h => hs0 (Subtype.ext h.symm)
    have p1 : (s:ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs1 (Subtype.ext h)
    refine ⟨logit s, ?_⟩
    have e : sig (logit s) = s := Subtype.ext (sig_logit p0 p1)
    show logit (φ (sig (logit s)) : ℝ) = r
    rw [e, hs, logit_sig]

/-- The same reading, before the chart value is unpacked. -/
theorem chord_read_packed (p : Seed) (θ : ℝ) (f : Lens) (hv : f.valid) (he : f.entry = pt (-1))
    (hx : f.exit = pt 1) (b : Ray) (hb : ProperLine (sheets p θ b 0))
    (hcl : ∀ t, Ray.logPath ⊤ b t ∈ closure (points f.dom)) (G : SphereMap)
    (hG : EqOn G f.chart (closure half)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧ Function.Surjective τ ∧
      ∀ t, (f.transit p θ b).run (sig t) ∈ closure half ∧
        G ((f.transit p θ b).run (sig t)) = packed (Ray.logPath ⊤ b (τ t)) := by
  set B := sheets p θ b 0 with hB
  have hpos : ∀ t, B.pos t = Ray.logPath ⊤ b t := fun t => by
    rw [hB, sheets_pos, deck_zero]
  have hbij := hv.2.2.2.1
  set g := InverseOn f.chart (closure half) with hg
  have hK : IsCompact (closure f.room) := isClosed_closure.isCompact
  have hgc : ContinuousOn g (closure f.room) := by
    rw [← hbij.image_eq]
    exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hv.2.2.1 hbij.injOn
  have hgs : ∀ y ∈ closure f.room, g y ∈ closure half ∧ f.chart (g y) = y := fun y hy =>
    N14_1.inverseOn_spec (hbij.image_eq ▸ hy)
  have hmem : ∀ u, lineRaw B hb u ∈ closure f.room := fun u => by
    rw [lineRaw_apply]
    unfold lineFun
    split_ifs with h0 h1
    · rw [← he]
      exact hbij.mapsTo zero_mem_closure_half
    · rw [← hx]
      exact hbij.mapsTo pole_mem_closure_half
    · have h := hcl (logit u)
      rw [← hpos] at h
      exact image_closure_subset_closure_image continuous_packed (mem_image_of_mem _ h)
  have hq : (B.packedLine).between f.entry f.exit = B.packedLine := by
    have hs : B.packedLine.start = pt (-1) := packedLine_start hb
    have hf : B.packedLine.finish = pt 1 := packedLine_finish hb
    rw [he, hx, ← hs, ← hf]
    exact between_ends (packedLine_simple hb)
  have hT : f.transit p θ b =
      Curve.ofRaw (N17_2Chart.comp g (lineRaw B hb) hgc hmem) := by
    unfold Lens.transit Lens.traversal
    rw [← hB, hq, packedLine_eq hb]
    exact N17_2Chart.map_ofRaw hK hmem hgc
  have hinj : Function.Injective (N17_2Chart.comp g (lineRaw B hb) hgc hmem) := by
    intro u v huv
    have h : g (lineRaw B hb u) = g (lineRaw B hb v) := huv
    have e := congrArg f.chart h
    rw [(hgs _ (hmem u)).2, (hgs _ (hmem v)).2] at e
    exact lineRaw_injective hb e
  obtain ⟨φ, hφc, hφm, h0, h1, hφs, hrun⟩ := N27_3.run_ofRaw_inj hinj
  obtain ⟨τ, hτc, hτm, hτs, hτ⟩ := logit_clock hφc hφm h0 h1 hφs
  refine ⟨τ, hτc, hτm, hτs, fun t => ?_⟩
  have hr : (f.transit p θ b).run (sig t) = g (lineRaw B hb (φ (sig t))) := by
    rw [hT, hrun]
    rfl
  obtain ⟨g1, g2⟩ := hgs _ (hmem (φ (sig t)))
  refine ⟨hr ▸ g1, ?_⟩
  rw [hr, hG g1, g2, lineRaw_apply]
  have h01 := (hτ t).2
  unfold lineFun
  rw [if_neg (not_le.2 h01.1), if_neg (not_le.2 h01.2), ← (hτ t).1, hpos]

/-- The chord of a lens along a ray, read through the chart of the lens, is the
log path of the ray up to a change of clock. -/
theorem chord_read (p : Seed) (θ : ℝ) (f : Lens) (hv : f.valid) (he : f.entry = pt (-1))
    (hx : f.exit = pt 1) (b : Ray) (hb : ProperLine (sheets p θ b 0))
    (hcl : ∀ t, Ray.logPath ⊤ b t ∈ closure (points f.dom)) (G : SphereMap)
    (hG : EqOn G f.chart (closure half)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMono τ ∧ Function.Surjective τ ∧
      ∀ t, (f.transit p θ b).run (sig t) ∈ closure half ∧
        unpack (G ((f.transit p θ b).run (sig t))) = Ray.logPath ⊤ b (τ t) := by
  obtain ⟨τ, hτc, hτm, hτs, hτ⟩ := chord_read_packed p θ f hv he hx b hb hcl G hG
  exact ⟨τ, hτc, hτm, hτs, fun t => ⟨(hτ t).1, by rw [(hτ t).2, unpack_packed]⟩⟩

/-- Exit paths do not depend on the clock of the ray. -/
theorem exitPath_clock {e R : PlaneRay} {τ : ℝ → ℝ} (hτc : Continuous τ) (hτm : StrictMono τ)
    (hτs : Function.Surjective τ) (hR : ∀ t, R.η t = e.η (τ t)) (he : N29_1.TipProps e)
    (V : Window) (h0 : (0:ℂ) ∈ points V) (hbd : Bornology.IsBounded (points V)) :
    R.exitPath V = e.exitPath V := by
  set E := hτm.orderIsoOfSurjective τ hτs with hE
  have hEτ : ∀ t, E t = τ t := fun t => rfl
  set S := {s | e.η s ∉ points V} with hS
  have hne : S.Nonempty := by
    have h : ∀ᶠ t in atTop, e.η t ∈ (points V)ᶜ := he.infty hbd.compl
    obtain ⟨t, ht⟩ := h.exists
    exact ⟨t, ht⟩
  have hbb : BddBelow S := by
    have hV : points V ∈ 𝓝 (0:ℂ) := V.2.mem_nhds h0
    obtain ⟨T, hT⟩ := N29_1.eventually_mem_atBot he hV
    exact ⟨T, fun s hs => le_of_lt (lt_of_not_ge fun h => hs (hT s h))⟩
  have hSR : {s | R.η s ∉ points V} = E.symm '' S := by
    ext s
    rw [E.symm.image_eq_preimage_symm]
    simp [hS, hR, hEτ]
  have hexit : R.exitTime V = E.symm (e.exitTime V) := by
    unfold PlaneRay.exitTime
    rw [hSR]
    exact (E.symm.map_csInf' hne hbb).symm
  set s := e.exitTime V with hs
  set s' := R.exitTime V with hs'
  have hss : τ s' = s := by
    rw [← hEτ, hexit]
    exact E.apply_symm_apply s
  -- the change of clock on the unit interval
  set ψ : ℝ → ℝ := fun t => if t ≤ 0 then 0 else Real.exp (τ (s' + Real.log t) - s) with hψ
  have hbot : Tendsto τ atBot atBot := by
    have h := E.tendsto_atBot
    exact h
  have hψ0 : ∀ t, 0 ≤ ψ t := fun t => by
    simp only [hψ]
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hψm : Monotone ψ := fun a b hab => by
    by_cases ha : a ≤ 0
    · have : ψ a = 0 := if_pos ha
      rw [this]
      exact hψ0 b
    · have ha' : 0 < a := lt_of_not_ge ha
      have hb' : ¬b ≤ 0 := not_le.2 (lt_of_lt_of_le ha' hab)
      simp only [hψ, if_neg ha, if_neg hb']
      exact Real.exp_le_exp.2 (sub_le_sub_right (hτm.monotone
        (add_le_add le_rfl (Real.log_le_log ha' hab))) _)
  have hψ1 : ψ 1 = 1 := by
    simp only [hψ, if_neg (not_le.2 one_pos), Real.log_one, add_zero, hss, sub_self,
      Real.exp_zero]
  have hψc : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with h | h | h
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      filter_upwards [eventually_lt_nhds h] with u hu
      exact (if_pos hu.le).symm
    · subst h
      have h0' : ψ 0 = 0 := if_pos le_rfl
      rw [Metric.continuousAt_iff']
      intro ε hε
      rw [h0']
      have hlim : Tendsto (fun t => Real.exp (τ (s' + Real.log t) - s)) (𝓝[>] 0) (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (-s) ?_)
        exact hbot.comp (tendsto_atBot_add_const_left _ s'
          (Real.tendsto_log_nhdsNE_zero.mono_left
            (nhdsWithin_mono _ fun x hx => ne_of_gt hx)))
      have h1 := Metric.tendsto_nhds.1 hlim ε hε
      rw [eventually_nhdsWithin_iff] at h1
      filter_upwards [h1] with u hu
      by_cases hu0 : u ≤ 0
      · have : ψ u = 0 := if_pos hu0
        rw [this, dist_self]
        exact hε
      · have : ψ u = Real.exp (τ (s' + Real.log u) - s) := if_neg hu0
        rw [this]
        exact hu (lt_of_not_ge hu0)
    · have hc : ContinuousAt (fun t => Real.exp (τ (s' + Real.log t) - s)) t :=
        Real.continuous_exp.continuousAt.comp ((hτc.continuousAt.comp
          (continuousAt_const.add (Real.continuousAt_log h.ne'))).sub continuousAt_const)
      refine hc.congr ?_
      filter_upwards [eventually_gt_nhds h] with u hu
      exact (if_neg (not_le.2 hu)).symm
  have hψI : ∀ u : unitInterval, ψ u ∈ unitInterval := fun u =>
    ⟨hψ0 _, hψ1 ▸ hψm u.2.2⟩
  set φ : unitInterval → unitInterval := fun u => ⟨ψ u, hψI u⟩ with hφ
  have hφc : Continuous φ := (hψc.comp continuous_subtype_val).subtype_mk _
  have hφm : Monotone φ := fun a b h => hψm h
  have hφ0 : φ 0 = 0 := Subtype.ext (if_pos le_rfl)
  have hφ1 : φ 1 = 1 := Subtype.ext hψ1
  have hcont : ContinuousOn (fun t : ℝ => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t)))
      unitInterval := N30_2Cpl.prefix_continuousOn he.cont he.zero s
  set r : RawCurve := ⟨fun u => (fun t : ℝ => if t ≤ 0 then pt 0 else
    pt (e.η (s + Real.log t))) u, hcont.restrict⟩ with hr
  have h1 : e.exitPath V = Curve.ofRaw r := by
    unfold PlaneRay.exitPath PlaneRay.prefixTo
    exact N17_2Chart.ofFun_eq fun u => rfl
  have h2 : R.exitPath V = Curve.ofRaw (r.comp ⟨φ, hφc⟩) := by
    unfold PlaneRay.exitPath PlaneRay.prefixTo
    refine N17_2Chart.ofFun_eq fun u => ?_
    show (if ψ u ≤ 0 then pt 0 else pt (e.η (s + Real.log (ψ u)))) =
      (if (u:ℝ) ≤ 0 then pt 0 else pt (R.η (R.exitTime V + Real.log u)))
    by_cases hu : (u:ℝ) ≤ 0
    · have : ψ u = 0 := if_pos hu
      rw [this, if_pos le_rfl, if_pos hu]
    · have : ψ u = Real.exp (τ (s' + Real.log u) - s) := if_neg hu
      rw [this, if_neg (not_le.2 (Real.exp_pos _)), if_neg hu, Real.log_exp, hR, ← hs']
      congr 2
      ring
  rw [h1, h2]
  exact Quot.sound (N5_2.matchCost_comp_zero r hφc hφm hφ0 hφ1)

end IGBlueprint.Lib.N34_3

end
