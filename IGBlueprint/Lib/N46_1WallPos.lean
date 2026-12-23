import IGBlueprint.Lib.N34_3_SepRays
import IGBlueprint.Lib.N46_1Ground
import IGBlueprint.Lib.N28_4FinCanon
import IGBlueprint.Lib.N24_5Closed
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N28_3ReplicaFamily

/-!
Node 46.1.  The positions on the two wall lines of the sector are measurable in the field, so a
measurable chart of the sector can be taken between them.
-/
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N46_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_12Fin

variable {K : ℝ} {p : Seed}

private theorem wp_q (hK : 8 ≤ K) (hp : p.sector K) : p.q ≤ 2 := by
  rw [hp.2.1]; unfold dual; rw [div_le_iff₀ (by linarith)]; linarith

/-- In the sector case with `8 ≤ K` the rays do not touch themselves. -/
private theorem wp_avoid (hK : 8 ≤ K) (hp : p.sector K) : avoid p.q ≤ p.ρ := by
  have hq2 := wp_q hK hp
  obtain ⟨-, -, hg, hr⟩ := hp
  have hq0 : 0 < p.q := hg.1
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq0
  have hs2 : Real.sqrt p.q ^ 2 = p.q := Real.sq_sqrt hq0.le
  have key : p.r - period p.q / 2 = (p.ρ + p.q / 2) * (π / Real.sqrt p.q) := by
    unfold Seed.r period chi lam QuantumZipper.chiC InteractingSLE.sleLambda
    field_simp
    rw [hs2]
    ring
  have h0 : 0 ≤ (p.ρ + p.q / 2) * (π / Real.sqrt p.q) := by rw [← key]; linarith
  have h1 : 0 ≤ p.ρ + p.q / 2 := nonneg_of_mul_nonneg_left h0 (div_pos Real.pi_pos hs)
  unfold avoid; linarith

private theorem wp_addIndex_cont {e : PlaneRay} (h : e ∈ N20_0.planeCont) (i : ℤ) :
    e.addIndex i ∈ N20_0.planeCont :=
  ⟨⟨h.1.1.add continuous_const, h.1.2⟩, h.2⟩

private def wpSeq (e : PlaneRay) : Ray :=
  fun n => (N20_0.planeContinuous e).exitRay (exhauster ⊤ n)

private theorem measurable_wpSeq : Measurable wpSeq :=
  measurable_pi_iff.2 fun n => N22_1.measurable_exitRay_version (exhauster ⊤ n)

private theorem wpSeq_eq {e : PlaneRay} (h : e ∈ N20_0.planeCont) : wpSeq e = e.sequence := by
  funext n
  show (N20_0.planeContinuous e).exitRay (exhauster ⊤ n) = e.exitRay (exhauster ⊤ n)
  rw [show N20_0.planeContinuous e = e from if_pos h]

/-- **A measurable reader of the wall lines.**  On a measurable set of rays, which holds the walls
of the field and of the grounded field, the log path is a measurable function of the ray. -/
theorem exists_wallReader (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K) :
    ∃ G : Set Ray, ∃ Λ : ℝ → Ray → ℂ, MeasurableSet G ∧ (∀ t, Measurable (Λ t)) ∧
      (∀ a ∈ G, N34_3.NiceRay a ∧ ∀ t, Λ t a = Ray.logPath ⊤ a t) ∧
      AEMeasurable (fun x : WPField p.r => sectorWalls p x.rep) (wpField p.r) ∧
      ∀ᵐ x ∂wpField p.r, ∀ g, g = x.rep ∨ g = sectorField p x →
        (sectorWalls p g).1 ∈ G ∧ (sectorWalls p g).2 ∈ G := by
  have hg : p.good := hp.2.2.1
  have hk : p.q < 4 := by linarith [wp_q hK hp]
  obtain ⟨G, Λ, hGm, hΛm, hG, hae⟩ := N34_3.exists_reader_all hg hk (wp_avoid hK hp)
  choose u _ _ hu using fun t : ℝ => Real.exists_seq_rat_strictMono_tendsto t
  set L : ℝ → Ray → ℂ := fun t a => limUnder atTop (fun n => Λ (u t n) a) with hL
  have hLm : ∀ t, Measurable (L t) := fun t =>
    (StronglyMeasurable.limUnder (l := atTop) fun n => (hΛm (u t n)).stronglyMeasurable).measurable
  have hLG : ∀ a ∈ G, N34_3.NiceRay a ∧ ∀ t, L t a = Ray.logPath ⊤ a t := by
    intro a ha
    obtain ⟨hN, hq⟩ := hG a ha
    refine ⟨hN, fun t => Tendsto.limUnder_eq ?_⟩
    have h := (hN.1.tendsto t).comp (hu t)
    exact h.congr fun n => (hq (u t n)).symm
  -- the plane version of the ray
  have hΦ : PlaneVersion p (planeVersion p) :=
    Classical.epsilon_spec (N29_1.exists_planeVersion_of_good hg hk)
  have hray : ∀ᵐ e ∂p.rayLaw, ∀ i : ℤ,
      (e.addIndex i).sequence ∈ G ∧ e.addIndex i ∈ N20_0.planeCont := by
    filter_upwards [hae, (N21_3.rayLaw_planeLaw p hg).2.1] with e h1 he i
    have h := N20_0.continuous_of_generated he.1
    exact ⟨h1 i, wp_addIndex_cont ⟨h, he.2.1⟩ i⟩
  have hent : ∀ᵐ y ∂entrance p, ∀ i : ℤ,
      (y.1.addIndex i).sequence ∈ G ∧ y.1.addIndex i ∈ N20_0.planeCont := by
    refine ae_of_ae_map (μ := entrance p) (f := Prod.fst)
      (p := fun e : PlaneRay => ∀ i : ℤ,
        (e.addIndex i).sequence ∈ G ∧ e.addIndex i ∈ N20_0.planeCont)
      measurable_fst.aemeasurable ?_
    rw [N24_5.Closed.map_fst_entrance hg]
    exact hray
  have key : ∀ α : ℝ, ∀ᵐ x ∂wpField p.r, ∀ i : ℤ,
      ((planeVersion p (reduceField p.r (shift x.rep (α * p.σ)))).addIndex i).sequence ∈ G ∧
      (planeVersion p (reduceField p.r (shift x.rep (α * p.σ)))).addIndex i ∈ N20_0.planeCont := by
    intro α
    have h : ∀ᵐ h ∂plaw p, ∀ i : ℤ,
        ((con (planeVersion p) α h).addIndex i).sequence ∈ G ∧
        (con (planeVersion p) α h).addIndex i ∈ N20_0.planeCont :=
      ae_read hg hΦ 0 _ (Q := fun y => ∀ i : ℤ,
        (y.1.addIndex i).sequence ∈ G ∧ y.1.addIndex i ∈ N20_0.planeCont) hent
    unfold plaw at h
    rw [N28_3.plane_background_law hg] at h
    filter_upwards [ae_of_ae_map (N21_2.measurable_rep (N21_2.seed_r_pos hg)).aemeasurable h]
      with x hx
    rwa [show con (planeVersion p) α x.rep
        = planeVersion p (reduceField p.r (shift x.rep (α * p.σ))) from
      congrArg (planeVersion p) (show nf p.r 0 (α * p.σ) x.rep
          = reduceField p.r (shift x.rep (α * p.σ)) from
        congrArg (reduceField p.r) (N29_1.moveField_plane_zero _ _))] at hx
  have ray : ∀ (x : WPField p.r) (α : ℝ), (∀ i : ℤ,
      ((planeVersion p (reduceField p.r (shift x.rep (α * p.σ)))).addIndex i).sequence ∈ G ∧
      (planeVersion p (reduceField p.r (shift x.rep (α * p.σ)))).addIndex i ∈ N20_0.planeCont) →
      ∀ g, g = x.rep ∨ g = sectorField p x →
        (originRay p α g).sequence ∈ G ∧ originRay p α g ∈ N20_0.planeCont := by
    intro x α h g hgx
    have hred : reduceField p.r (shift g (α * p.σ))
        = reduceField p.r (shift x.rep (α * p.σ)) := by
      rcases hgx with rfl | rfl
      · rfl
      · set m : ℤ := (lowerWall p x.rep).sequence.groundIndex
        show reduceField p.r (shift (shift x.rep ((m : ℝ) * p.r)) (α * p.σ))
          = reduceField p.r (shift x.rep (α * p.σ))
        rw [N25_2Pin.shift_shift, add_comm, ← N25_2Pin.shift_shift]
        exact N34_3.reduceField_shift_int p.r _ m
    unfold originRay
    dsimp only
    rw [hred]
    exact h _
  have hmeas : ∀ α : ℝ, AEMeasurable (fun x : WPField p.r => (originRay p α x.rep).sequence)
      (wpField p.r) := by
    intro α
    refine (measurable_wpSeq.comp_aemeasurable (N40_2Rep.originRay_spec hg hk α).1).congr ?_
    filter_upwards [key α] with x hx
    exact wpSeq_eq (ray x α hx x.rep (Or.inl rfl)).2
  refine ⟨G, L, hGm, hLm, hLG, (hmeas (π / 2)).prodMk (hmeas (3 * π / 2)), ?_⟩
  filter_upwards [key (π / 2), key (3 * π / 2)] with x h1 h2 g hgx
  exact ⟨(ray x _ h1 g hgx).1, (ray x _ h2 g hgx).1⟩

/-- **The two wall lines as measurable random proper lines.**  For any almost sure property `Q`
of the field, every value of the pair is the pair of wall lines of a field with `Q`, and almost
surely of the field itself. -/
theorem exists_measurable_wallLines (K : ℝ) (p : Seed) (hK : 8 ≤ K) (hp : p.sector K)
    (Q : WPField p.r → Prop) (hQ : ∀ᵐ x ∂wpField p.r, Q x) :
    ∃ a c : WPField p.r → Passage, (∀ x, N34_3.ProperLine (a x)) ∧
      (∀ x, N34_3.ProperLine (c x)) ∧ (∀ t, Measurable fun x => (a x).pos t) ∧
      (∀ t, Measurable fun x => (c x).pos t) ∧
      (∀ x, ∃ y, Q y ∧ wallLines p (sectorWalls p y.rep) = (a x, c x)) ∧
      ∀ᵐ x ∂wpField p.r, wallLines p (sectorWalls p x.rep) = (a x, c x) := by
  classical
  have : IsProbabilityMeasure (wpField p.r) := (N21_2.wpField_isWP p hp.2.2.1).1
  obtain ⟨G, L, hGm, hLm, hG, hW, hae⟩ := exists_wallReader K p hK hp
  set W := hW.mk with hWdef
  have hWm : Measurable W := hW.measurable_mk
  have hgood : ∀ᵐ x ∂wpField p.r,
      Q x ∧ sectorWalls p x.rep = W x ∧ (W x).1 ∈ G ∧ (W x).2 ∈ G := by
    filter_upwards [hQ, hW.ae_eq_mk, hae] with x h1 h2 h3
    have h4 := h3 x.rep (Or.inl rfl)
    rw [h2] at h4
    exact ⟨h1, h2, h4⟩
  obtain ⟨N, hN0, hNm, hNz⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  set S : Set (WPField p.r) := Nᶜ with hS
  have hSm : MeasurableSet S := hNm.compl
  have hSg : ∀ x ∈ S, Q x ∧ sectorWalls p x.rep = W x ∧ (W x).1 ∈ G ∧ (W x).2 ∈ G :=
    fun x hx => by_contra fun h => hx (hN0 h)
  have hSae : ∀ᵐ x ∂wpField p.r, x ∈ S := measure_eq_zero_iff_ae_notMem.1 hNz
  obtain ⟨x₀, hx₀⟩ := hSae.exists
  set Z : WPField p.r → Walls := fun x => if x ∈ S then W x else W x₀ with hZ
  have hZm : Measurable Z := hWm.ite hSm measurable_const
  have hZS : ∀ x, ∃ y ∈ S, Z x = W y := by
    intro x
    by_cases hx : x ∈ S
    · exact ⟨x, hx, if_pos hx⟩
    · exact ⟨x₀, hx₀, if_neg hx⟩
  have hZG : ∀ x, (Z x).1 ∈ G ∧ (Z x).2 ∈ G := by
    intro x
    obtain ⟨y, hy, e⟩ := hZS x
    rw [e]; exact (hSg y hy).2.2
  have line : ∀ (θ : ℝ) (b : Ray), b ∈ G → N34_3.ProperLine (sheets p θ b 0) := fun θ b hb =>
    N34_3.properLine_of (hG b hb).1 0 fun _ => rfl
  have pos : ∀ (θ : ℝ) (b : Ray), b ∈ G → ∀ t, (sheets p θ b 0).pos t = L t b := by
    intro θ b hb t
    rw [N34_3.sheets_pos, N34_3.deck_zero, (hG b hb).2 t]
  refine ⟨fun x => (wallLines p (Z x)).1, fun x => (wallLines p (Z x)).2,
    fun x => line _ _ (hZG x).1, fun x => line _ _ (hZG x).2, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · have e : (fun x => (wallLines p (Z x)).1.pos t) = fun x => L t (Z x).1 :=
      funext fun x => pos _ _ (hZG x).1 t
    rw [e]; exact (hLm t).comp (measurable_fst.comp hZm)
  · have e : (fun x => (wallLines p (Z x)).2.pos t) = fun x => L t (Z x).2 :=
      funext fun x => pos _ _ (hZG x).2 t
    rw [e]; exact (hLm t).comp (measurable_snd.comp hZm)
  · intro x
    obtain ⟨y, hy, e⟩ := hZS x
    exact ⟨y, (hSg y hy).1, by rw [(hSg y hy).2.1, ← e]⟩
  · filter_upwards [hSae] with x hx
    have e : Z x = W x := if_pos hx
    rw [(hSg x hx).2.1, ← e]

/-- The walls of the grounded field lie almost surely in the set of the reader, for their law. -/
theorem ae_walls_mem (p : Seed) (G : Set Ray) (hGm : MeasurableSet G)
    (hm : AEMeasurable (sectorWalls p ∘ sectorField p) (wpField p.r))
    (h : ∀ᵐ x ∂wpField p.r, (sectorWalls p (sectorField p x)).1 ∈ G ∧
      (sectorWalls p (sectorField p x)).2 ∈ G) :
    ∀ᵐ d ∂(wpField p.r).map (sectorWalls p ∘ sectorField p), d.1 ∈ G ∧ d.2 ∈ G :=
  (ae_map_iff hm ((measurable_fst hGm).inter (measurable_snd hGm))).2 h

end IGBlueprint.Lib.N46_1
