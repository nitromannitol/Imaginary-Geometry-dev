import IGBlueprint.Lib.N78_ReadAngle
import IGBlueprint.Lib.N78_DiskLift
import IGBlueprint.Lib.N78_EdgeAngle
import IGBlueprint.Lib.N79_1Cut
import IGBlueprint.Lib.N79_2Cover
import IGBlueprint.Lib.N79_2DiskTurn
import IGBlueprint.Lib.N79_2EdgeLimit
import IGBlueprint.Lib.N79_2Glue
import IGBlueprint.Lib.N74_1Kernel
import IGBlueprint.Lib.N9_8D

/-!
# Step 1a of 79.1, `StartStep`: the field of a marked cut

For a marked cut, with no bound on the modulus: the lift of the disk coordinate and its turn are harmonic, the mean of the regular
field exists and has the heights of the inner edge as limits, `I.window` is Greenian and its mean is harmonic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1PosSta

open IGBlueprint IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_2 (Cover IsCylinder logMap logMap_props strip leftData)

variable {I : AnnularCut}

theorem isOpen_outer (I : AnnularCut) : IsOpen I.outer.region :=
  IsOpen.connectedComponentIn
    ((N9_8.isClosed_trace _).union (N9_8.isClosed_trace _)).isOpen_compl

theorem compl_fill (I : AnnularCut) : I.fillᶜ = connectedComponentIn I.stub.traceᶜ pole := compl_compl _

theorem isOpen_compl_fill (I : AnnularCut) : IsOpen I.fillᶜ := by
  rw [compl_fill]
  exact IsOpen.connectedComponentIn (N9_8.isClosed_trace _).isOpen_compl

theorem turn_facts (hI : I.marked) :
    (∀ w ∈ I.openStrip, I.diskLift (deck 1 w) = deck 1 (I.diskLift w)) ∧
      InnerProductSpace.HarmonicOnNhd (fun w => (I.diskLift w).im) I.openStrip ∧
      InnerProductSpace.HarmonicOnNhd I.diskTurn I.openStrip ∧
      ∀ w ∈ I.openStrip, I.diskTurn (deck 1 w) = I.diskTurn w := by
  obtain ⟨h1, h2, h3⟩ := N78_Member.diskLift_spec I hI
  have hpole := N78_Member.pole_notMem_region I hI
  have hzero := N78_Member.zero_mem_fill I hI
  obtain ⟨hgood, hfill, -, hm, hext, -⟩ := hI
  obtain ⟨-, -, hd0, hdisk, -⟩ := hgood
  have hdk : ∀ w : ℂ, deck 1 w = w + (2 * π : ℝ) * Complex.I := fun w => by simp [deck, fullTurn]
  obtain ⟨a1, a2, τ, b1, b2, b3, b4, b5⟩ := N79_2.disk_turn (O := I.outer.region) (Dm := I.fillᶜ) hm hext (isOpen_outer I)
    isPreconnected_connectedComponentIn hpole (isOpen_compl_fill I) (by rw [compl_compl]; exact hfill)
    (by rw [compl_compl]; exact ⟨_, hzero⟩) hdisk (by rw [hd0]; exact fun h => h.2 hzero) h1 h2 h3
  have hτ : Lift I.openStrip I.diskLift I.diskTurn ∧ Tendsto I.diskTurn (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0) :=
    Classical.epsilon_spec (p := fun a : ℂ → ℝ => Lift I.openStrip I.diskLift a ∧ Tendsto a (𝓝[I.openStrip] (I.modulus : ℂ)) (𝓝 0))
      ⟨τ, b1, b2⟩
  have he : EqOn I.diskTurn τ I.openStrip := b5 _ hτ.1 hτ.2
  refine ⟨fun w hw => by rw [hdk, hdk]; exact a1 w hw, a2, ?_, fun w hw => ?_⟩
  · exact fun z hz => (InnerProductSpace.harmonicAt_congr_nhds
      (he.eventuallyEq_of_mem ((N78_Member.isOpen_openStrip I).mem_nhds hz))).2 (b3 z hz)
  · rw [he hw, he (I.deck_mem_openStrip 1 hw), hdk]
    exact b4 w hw

/-- The words of `N79_2Glue`. -/
theorem cylinder_iff (p : PairParameters) (I : AnnularCut) (u : ℂ → ℝ) :
    IsCylinder I.modulus p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) I.rightBank u ↔ I.harmonicCylinder p u := by
  have e1 : ∀ z : ℂ, deck 1 z = z + (2 * π : ℝ) * Complex.I := fun z => by simp [deck, fullTurn]
  unfold IsCylinder AnnularCut.harmonicCylinder
  simp only [e1]
  exact Iff.rfl

theorem exists_mean (p : PairParameters) (hI : I.marked) : ∃ u, I.harmonicCylinder p u := by
  obtain ⟨u, hu⟩ := N79_2.exists_isCylinder hI.2.2.2.1 p.r I.driver I.force (-π * chi p.q / 2) (-lam p.q) (lam p.q - p.r) I.outer.jumps
    (I.edgeAngle_continuous hI) (I.edgeAngle_mono hI).injective
  exact ⟨u, (cylinder_iff p I u).1 hu⟩

theorem mean_spec (p : PairParameters) (hI : I.marked) : I.harmonicCylinder p (I.regularMean p) :=
  Classical.epsilon_spec (exists_mean p hI)

/-- The mean of the field at a height of the inner edge, as a limit from the whole strip. -/
theorem mean_left (p : PairParameters) (hI : I.marked) {y : ℝ} (hy : ∀ j : ℤ, y ≠ I.driver + 2 * π * j ∧ y ≠ I.force + 2 * π * j) :
    Tendsto (I.regularMean p) (𝓝[I.openStrip] ((y : ℂ) * Complex.I)) (𝓝 (I.leftHeight p y + γ p * y)) :=
  N79_2.tendsto_cylinder_left hI.2.2.2.1 ((cylinder_iff p I _).2 (mean_spec p hI)) hy

theorem read_mean (p : PairParameters) (hI : I.marked) {w : ℂ} (hw : w ∈ I.openStrip) :
    I.physicalMean p (localCoord (I.logPoint ∘ value) w) - γ p * (I.diskLift w).im - chi p.q * I.diskTurn w
      = I.regularMean p w - γ p * w.im :=
  I.read_of_lift p hI (exists_mean p hI) (turn_facts hI).1 (turn_facts hI).2.2.2 w hw

/-! ### The window -/

/-- The strip read at the physical points. -/
def E (I : AnnularCut) : ℂ → ℂ := localCoord (I.logPoint ∘ value)

theorem map_facts (hI : I.marked) : DifferentiableOn ℂ (E I) I.openStrip ∧
    (∀ w ∈ I.openStrip, ∀ w' ∈ I.openStrip, E I w = E I w' → ∃ j : ℤ, w' = w + (j * (2 * π) : ℝ) * Complex.I) ∧
      E I '' I.openStrip = pt ⁻¹' I.region := by
  have hp : pole ∉ I.region := fun h => N78_Member.pole_notMem_region I hI h.1
  obtain ⟨h1, -, -, h4, h5⟩ := logMap_props (m := I.modulus) hI.2.2.2.2.1 hp
  exact ⟨h1, h4, h5⟩

/-- The point of the strip which `physicalMean` takes. -/
def back (I : AnnularCut) (z : ℂ) : ℂ := Classical.epsilon fun w : ℂ =>
    w.re ∈ Ioo 0 I.modulus ∧ w.im ∈ Ico 0 fullTurn ∧ I.logPoint w = pt z

theorem cover (hI : I.marked) : Cover I.modulus (E I) (back I) := by
  obtain ⟨h1, h2, h3⟩ := map_facts hI
  have hper : ∀ n : ℤ, ∀ w, E I (deck n w) = E I w := fun n w => by
    show value (I.logPoint (deck n w)) = value (I.logPoint w)
    rw [I.logPoint_deck]
  have hex : ∀ z ∈ E I '' I.openStrip, ∃ v : ℂ, v.re ∈ Ioo 0 I.modulus ∧ v.im ∈ Ico 0 fullTurn ∧ I.logPoint v = pt z := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 : (0:ℝ) < 2*π := by positivity
    refine ⟨deck (-⌊w.im/(2*π)⌋) w, I.deck_mem_openStrip _ hw, ?_, ?_⟩
    · have e : (deck (-⌊w.im/(2*π)⌋) w).im = 2*π * Int.fract (w.im/(2*π)) := by
        have h3 : (deck (-⌊w.im/(2*π)⌋) w).im = w.im - ⌊w.im/(2*π)⌋ * (2*π) := by
          simp [deck, fullTurn]
          ring
        rw [h3, Int.fract]
        field_simp
      rw [e]
      exact ⟨mul_nonneg h2.le (Int.fract_nonneg _), mul_lt_of_lt_one_right h2 (Int.fract_lt_one _)⟩
    · rw [logPoint_deck]
      exact ((I.logPoint_read hI).1 w hw).symm
  have hsp := fun z hz => Classical.epsilon_spec (hex z hz)
  refine ⟨h1, fun w _ => ?_, h2, fun z hz => (hsp z hz).1, fun z hz => ?_⟩
  · have := hper 1 w
    rwa [show deck 1 w = w + (2 * π : ℝ) * Complex.I by simp [deck, fullTurn]] at this
  · show value (I.logPoint (back I z)) = z
    rw [show I.logPoint (back I z) = pt z from (hsp z hz).2.2]
    rfl

theorem points_window (hI : I.marked) : points I.window = E I '' I.openStrip := by
  have h := (cover hI).isOpen_image
  have e := (map_facts hI).2.2
  show interior (pt ⁻¹' I.region) = _
  rw [← e]
  exact h.interior_eq

theorem maps_window (hI : I.marked) : MapsTo (E I) I.openStrip (points I.window) := fun w hw => by
  rw [points_window hI]; exact mem_image_of_mem _ hw

theorem harmonic_mean (p : PairParameters) (hI : I.marked) : Harmonic (points I.window) (I.physicalMean p) := by
  rw [points_window hI]
  obtain ⟨t1, t2, t3, t4⟩ := turn_facts hI
  have hdk : ∀ w : ℂ, w + (2 * π : ℝ) * Complex.I = deck 1 w := fun w => by simp [deck, fullTurn]
  have him : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => w.im) I.openStrip := fun z _ => by
    have h : InnerProductSpace.HarmonicAt (fun w : ℂ => (w : ℂ).im) z := analyticAt_id.harmonicAt_im
    exact h
  have hf : InnerProductSpace.HarmonicOnNhd
      (fun w => I.regularMean p w + γ p*((I.diskLift w).im-w.im) + chi p.q*I.diskTurn w) I.openStrip := by
    have h := ((mean_spec p hI).1.add ((t2.sub him).const_smul (c := γ p))).add (t3.const_smul (c := chi p.q))
    exact h
  refine (cover hI).harmonicOnNhd_comp hf fun w hw => ?_
  have hw' : w ∈ I.openStrip := hw
  have e : (deck 1 w).im = w.im + 2 * π := by simp [deck, fullTurn]
  have e' : (deck 1 (I.diskLift w)).im = (I.diskLift w).im + 2 * π := by simp [deck, fullTurn]
  rw [hdk, (mean_spec p hI).2.1 w hw, t1 w hw', t4 w hw', e, e']
  ring

/-- The stub is not one point. -/
theorem stub_nontrivial (hI : I.marked) : ¬ I.stub.trace.Subsingleton := by
  obtain ⟨-, -, -, -, -, -, -, ⟨e, he, hst, -⟩, -⟩ := hI
  intro h
  rw [hst, N27_1.PrefixState.trace_prefixTo he] at h
  have h0 := N74_1Ray.zero_mem_trace e I.time
  have hK : e.trace I.time = {0} := by
    refine Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 h0)
    exact OnePoint.coe_injective (h (mem_image_of_mem pt hz) (mem_image_of_mem pt h0))
  have hc : IsPreconnected ({pt 0}ᶜ : Set Sph) := by
    have h1 : IsPreconnected (pt '' ({0}ᶜ : Set ℂ)) :=
      ((isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) 0).isPreconnected).image _
        OnePoint.continuous_coe.continuousOn
    refine h1.subset_closure ?_ fun x hx => ?_
    · rintro _ ⟨z, hz, rfl⟩ e'
      exact hz (OnePoint.coe_injective e')
    · by_cases hp : x = pole
      · subst hp
        have h2 : Tendsto (fun n : ℕ => pt (n + 1 : ℂ)) atTop (𝓝 pole) := by
          refine OnePoint.tendsto_coe_infty.comp ?_
          rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
          have h3 : Tendsto (fun n : ℕ => ((n + 1 : ℝ))) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          refine h3.congr fun n => ?_
          have : ‖((n + 1 : ℕ) : ℂ)‖ = ((n + 1 : ℕ) : ℝ) := Complex.norm_natCast _
          push_cast at this
          exact this.symm
        refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)
        exact Nat.cast_add_one_ne_zero n
      · obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
        exact subset_closure ⟨z, fun h => hx (congrArg pt h), rfl⟩
  have hU : unboundedComp (e.trace I.time) = (pt '' e.trace I.time)ᶜ := by
    unfold unboundedComp
    rw [hK, image_singleton]
    exact hc.connectedComponentIn (fun h => OnePoint.infty_ne_coe _ h)
  have h1 := N74_1Kernel.exp_le_of_subset (N74_1Scale.inv_spec he I.time).1 h0 hU (r := Real.exp I.time / 2) (by positivity)
    (by rw [hK]; simp; positivity)
  linarith [Real.exp_pos I.time]

theorem greenian_window (hI : I.marked) : Greenian I.window := by
  have hne : (points I.window).Nonempty := by
    rw [points_window hI]; exact (N78_Member.nonempty_openStrip I hI).image _
  refine ⟨hne, N79_1Cut.zbAdmissible_of_curve (c := I.stub) ?_ (stub_nontrivial hI) fun z hz h => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, ⟨e, he, hst, -⟩, -⟩ := hI
    rw [hst, N27_1.PrefixState.trace_prefixTo he]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · have h1 : pt z ∈ I.region := (interior_subset hz : z ∈ pt ⁻¹' I.region)
    refine h1.2 ?_
    intro h2
    exact connectedComponentIn_subset _ _ h2 h

end IGBlueprint.Lib.N79_1PosSta
