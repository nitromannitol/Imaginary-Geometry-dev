import IGBlueprint.Lib.N30_1FinPlane
import IGBlueprint.Lib.N29_8PropPairs

/-!
# Node 30.1: the rays of a survey in any background

`ae_family`: almost surely the rays of a survey, up to any live times, are whole-plane rays with the
pair rule (`FamilyOf`). In the plane they are read from the field. In a proper domain the field is
coupled with a plane field which has the same local field in a compact window, as in 29.8, and the
stopped traces are read by the same maps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N30_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_8Prop
open IGBlueprint.Lib.N28_2Fin (exists_conditional_sample around_maps)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : Seed} {U : Window} {m : ℂ → ℝ} {n : ℕ}

/-- Translated windows together. -/
def un (z : Fin n → ℂ) (B : Fin n → Window) : Window :=
  ⟨⋃ i, (fun w => w - z i) ⁻¹' points (B i), isOpen_iUnion fun i =>
    (B i).isOpen.preimage (continuous_id.sub continuous_const)⟩

theorem maps_un (z : Fin n → ℂ) (B : Fin n → Window) (i : Fin n) :
    ∀ w ∈ points (B i), w + z i ∈ points (un z B) := fun w hw =>
  mem_iUnion.2 ⟨i, by show w + z i - z i ∈ points (B i); rwa [add_sub_cancel_right]⟩

theorem inside_un {z : Fin n → ℂ} {B : Fin n → Window}
    (h : ∀ i, insideCompactly (B i) (around U (z i))) : insideCompactly (un z B) U := by
  have h1 : closure (points (un z B)) ⊆ ⋃ i, (fun w => w + z i) '' closure (points (B i)) := by
    refine closure_minimal (iUnion_subset fun i w hw => mem_iUnion.2 ⟨i, w - z i,
      subset_closure (show w - z i ∈ points (B i) from hw), sub_add_cancel _ _⟩) ?_
    exact isClosed_iUnion_of_finite fun i =>
      ((h i).1.image (continuous_id.add continuous_const)).isClosed
  refine ⟨(isCompact_iUnion fun i => (h i).1.image (continuous_id.add continuous_const)
    ).of_isClosed_subset isClosed_closure h1, h1.trans (iUnion_subset fun i => ?_)⟩
  rintro _ ⟨w, hw, rfl⟩
  exact N25_1Fin.mem_around.1 ((h i).2 hw)

/-- The local fields seen from a seed with an angle. -/
theorem read_same' {O W : Window} {h : Fld U} {g : PlaneField} {N : ℤ} {z : ℂ} (hO : O ≤ U)
    (hW : W ≤ around U z) (hWO : ∀ w ∈ points W, w + z ∈ points O)
    (hN : restrictField O h = shift (restrictField O g) (N * p.r)) (c : ℝ) :
    reduceField p.r (restrictField W (moveField (around U z) z c h)) =
      reduceField p.r (restrictField W (moveField ⊤ z c g)) := by
  rw [← N29_11Fin.move_restrict hO hW around_maps hWO h,
    ← N29_11Fin.move_restrict le_top le_top (maps_top z) hWO g, hN, N29_12Fin.move_shift hWO,
    reduce_shift_int]

/-- **One pair of windows for each ray.** -/
theorem ae_same (hp : p.good) (hq : p.q < 4) (hG : PlaneGraph p) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hU : Greenian U) (hUt : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) [IsProbabilityMeasure P] {h : Ω → Fld U} {γ : Ω → Fin n → Ray}
    {z : Fin n → ℂ} {θ : Fin n → ℝ} (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) p P (z i) (θ i) h fun x => γ x i)
    {Q : (Fin n → PlaneRay) → Prop} (hQ : ∀ᵐ g ∂plaw p, Q fun i => rp F (z i) (θ i) g)
    (a b : Fin n → Window) (hP : ∀ i, Pr (a i) (b i))
    (hI : ∀ i, insideCompactly (b i) (around U (z i))) :
    ∀ᵐ x ∂P, ∃ e, Q e ∧ ∀ i, Same (around U (z i)) (a i) (γ x i) (e i).η := by
  have hprob := isProb_plaw hp
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · obtain ⟨g, hg⟩ := hQ.exists
    exact ae_of_all _ fun x => ⟨_, hg, fun i => hn.elim i⟩
  set O := un z b
  have hO : insideCompactly O U := inside_un hI
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hne : (points O).Nonempty :=
    ⟨0 + z i₀, maps_un z _ i₀ 0 ((hP i₀).2.2.2.1.2 (subset_closure (hP i₀).1))⟩
  have hbU : ∀ i, b i ≤ around U (z i) := fun i => subset_closure.trans (hI i).2
  choose G hGr using fun i => exists_reads hp hG (hP i)
  -- the coupling
  have hac : P.map (fun x => pfp p O (h x)) ≪ (plaw p).map (pfp p O) := by
    have h1 := pfp_ac hp hU hm hO hne
    rw [← hh.2, AEMeasurable.map_map_of_aemeasurable (measurable_pfp hp hne hOU).aemeasurable hh.1] at h1
    exact h1
  obtain ⟨J, hJ, hJ1, hJ2, hJe, hJx, -⟩ := exists_conditional_sample P (plaw p)
    ((measurable_pfp hp hne hOU).comp_aemeasurable hh.1) (measurable_pfp hp hne le_top) hac
  refine hJx (fun y => ∃ e, Q e ∧ ∀ i, Same (around U (z i)) (a i) (γ y.1 i) (e i).η) ?_ |>.mono
    fun x ⟨_, hx⟩ => hx
  -- the facts on both sides
  have hf1 : ∀ᵐ x ∂P, ∀ i, N25_1Fin.Rg p (around U (z i)) (γ x i) ∧
      N28_2Fin.Fine (around U (z i)) (γ x i) ∧
      G i (reduceField p.r (restrictField (b i)
        (moveField (around U (z i)) (z i) (θ i * p.σ) (h x)))) =
          (Ray.stop (around U (z i)) (a i) (γ x i)).exitPath (a i) := by
    rw [ae_all_iff]; intro i
    have hl : HasLawOn P (fun x => (γ x i, moveField (around U (z i)) (z i) (θ i * p.σ) (h x)))
        (maximal p (around U (z i)) fun w => m (w + z i) + θ i * p.σ) := by
      have h1 := (hs i).2.2
      dsimp only at h1
      rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
      exact h1
    have hV := N30_2Around.properData_around (z := z i) (θ i * p.σ) hU hUt hc hm (hs i).1
    have hb : (Background.proper U m).fits p :=
      ⟨Or.inl ⟨hU, hUt, hm, rfl⟩, hc, fun h => absurd h hUt⟩
    filter_upwards [N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV) hl,
      N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hq hb (hs i),
      (hGr i).proper hp hq hV (hP i) (hI i) hl] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  have hf2 : ∀ᵐ g ∂plaw p, ∀ i, Nice (rp F (z i) (θ i) g) ∧
      G i (reduceField p.r (restrictField (b i) (moveField ⊤ (z i) (θ i * p.σ) g))) =
        (rp F (z i) (θ i) g).exitPath (a i) := by
    rw [ae_all_iff]; intro i
    filter_upwards [ae_rp_nice hp hq hF (z i) (θ i), ae_read hp hF (z i) (θ i * p.σ)
      (Q := fun y => G i (y.2.part (b i)) = y.1.exitPath (a i)) (hGr i).ae] with g h1 h2
    refine ⟨h1, ?_⟩
    rw [← part_nf (N21_2.seed_r_pos hp)]; exact h2
  rw [← hJ1] at hf1
  filter_upwards [hJe, ae_of_ae_map measurable_fst.aemeasurable hf1,
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hf2),
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hQ)] with y h1 h2 h3 h4
  obtain ⟨N, hN⟩ := fields_rel hp hne (h := h y.1) (g := y.2) h1
  refine ⟨_, h4, fun i => ?_⟩
  refine same_of_exit (h2 i).1 (h2 i).2.1 (hP i).1
    ⟨(hP i).2.2.2.1.1, (hP i).2.2.2.1.2.trans (hbU i)⟩ (h3 i).1 ?_
  rw [← (h2 i).2.2, ← (h3 i).2, read_same' hOU (hbU i) (maps_un z b i) hN]

/-- **The family in a proper domain.** -/
theorem ae_proper (hp : p.good) (hq : p.q < 4) (hG : PlaneGraph p) {F : WPField p.r → PlaneRay}
    (hF : PlaneVersion p F) (hU : Greenian U) (hUt : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) [IsProbabilityMeasure P] {h : Ω → Fld U} {γ : Ω → Fin n → Ray}
    {z : Fin n → ℂ} {θ : Fin n → ℝ} (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) p P (z i) (θ i) h fun x => γ x i)
    {Q : (Fin n → PlaneRay) → Prop} (hQ : ∀ᵐ g ∂plaw p, Q fun i => rp F (z i) (θ i) g) :
    ∀ᵐ x ∂P, (∀ i, N28_2Fin.Fine (around U (z i)) (γ x i)) ∧
      ∀ T : Fin n → ℝ, (∀ i, Ray.live (around U (z i)) (γ x i) (T i)) → ∃ e, Q e ∧
        ∀ i, ∀ q ≤ T i, (e i).η q = N25_6Fin.posAt (around U (z i)) (γ x i) q := by
  have h1 : ∀ᵐ x ∂P, ∀ a b : Fin n → Finset (ℕ × ℕ), (∀ i, Pr (cw (a i)) (cw (b i))) →
      (∀ i, insideCompactly (cw (b i)) (around U (z i))) →
      ∃ e, Q e ∧ ∀ i, Same (around U (z i)) (cw (a i)) (γ x i) (e i).η := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : (∀ i, Pr (cw (a i)) (cw (b i))) ∧
        ∀ i, insideCompactly (cw (b i)) (around U (z i))
    · exact (ae_same hp hq hG hF hU hUt hc hm hh hs hQ (fun i => cw (a i)) (fun i => cw (b i))
        hab.1 hab.2).mono fun _ hx _ _ => hx
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hab
  have h2 : ∀ᵐ x ∂P, ∀ i, N25_1Fin.Rg p (around U (z i)) (γ x i) ∧
      N28_2Fin.Fine (around U (z i)) (γ x i) := by
    rw [ae_all_iff]; intro i
    have hl : HasLawOn P (fun x => (γ x i, moveField (around U (z i)) (z i) (θ i * p.σ) (h x)))
        (maximal p (around U (z i)) fun w => m (w + z i) + θ i * p.σ) := by
      have h1 := (hs i).2.2
      dsimp only at h1
      rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
      exact h1
    have hV := N30_2Around.properData_around (z := z i) (θ i * p.σ) hU hUt hc hm (hs i).1
    have hb : (Background.proper U m).fits p :=
      ⟨Or.inl ⟨hU, hUt, hm, rfl⟩, hc, fun h => absurd h hUt⟩
    filter_upwards [N25_1Fin.rg_proper (N25_1Fin.exitLaws_of N22_1Fin.n22_1_of hp hV) hl,
      N28_2Fin.ae_fine N22_1Fin.n22_1_of N23_1Fin.n23_1 hp hq hb (hs i)] with x h1 h2 using ⟨h1, h2⟩
  filter_upwards [h1, h2] with x x1 x2
  refine ⟨fun i => (x2 i).2, fun T hT => ?_⟩
  have key : ∀ i, ∃ a b, Pr (cw a) (cw b) ∧ insideCompactly (cw b) (around U (z i)) ∧
      ∀ q ≤ T i, N25_6Fin.posAt (around U (z i)) (γ x i) q ∈ points (cw a) := fun i => by
    obtain ⟨k, hk, -, hpos⟩ := (x2 i).2.at_live (hT i)
    have hKU : (γ x i k).trace (T i) ⊆ points (around U (z i)) := by
      rintro _ (rfl | ⟨q, hq, rfl⟩)
      · exact subset_closure.trans ((x2 i).1.ex.1 k).1.2.2.2 ((x2 i).1.ex.1 k).1.1
      · exact (x2 i).2.walks.inside k q (le_trans hq hk)
    obtain ⟨a, b, h3, h4, h5⟩ := exists_window (x2 i).1.ex (((x2 i).1.adm k).compact_trace (T i)) hKU
    exact ⟨a, b, h3, h4, fun q hq => by rw [hpos q hq]; exact h5 (Or.inr ⟨q, hq, rfl⟩)⟩
  choose a b h3 h4 h5 using key
  obtain ⟨e, he, hse⟩ := x1 a b h3 h4
  refine ⟨e, he, fun i q hq => ?_⟩
  obtain ⟨τ, -, h6, h7, -⟩ := hse i
  have hτ : T i < τ := by
    by_contra hcon
    exact h7 (h5 i τ (not_lt.1 hcon))
  exact h6 q (hq.trans hτ.le)

/-- **The family of a survey.** -/
theorem ae_family (R : Rules) (h27 : N28_4Fin.Frozen27_5) (h28 : Frozen28_2) (d : Survey n)
    {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hf : d.samples P h γ) :
    ∀ᵐ x ∂P, FamilyOf d (γ x) := by
  obtain ⟨hp, hq, ho, hb, hP, hh, hs, -⟩ := hf
  obtain ⟨F, hF⟩ := N29_2Closed.exists_planeVersion_of_good @h27 h28 hp hq
  have hG := planeGraph_of @h27 h28 hp hq
  have hpairs := ae_pairs R h27 h28 d hp hq ho hF
  have hQ : ∀ᵐ g ∂plaw d.p, (∀ i, Nice (rp F (d.z i) (d.θ i) g) ∧ Mode d.p (rp F (d.z i) (d.θ i) g)) ∧
      ∀ i j, PairRule (pos (rp F (d.z i) (d.θ i) g) (d.z i))
        (pos (rp F (d.z j) (d.θ j) g) (d.z j)) := by
    refine Filter.Eventually.and (ae_all_iff.2 fun i => ?_) hpairs
    filter_upwards [ae_rp_nice hp hq hF (d.z i) (d.θ i),
      ae_rp hp hF (d.z i) (d.θ i) (ae_mode hp hq)] with g h1 h2 using ⟨h1, h2⟩
  clear hpairs ho
  obtain ⟨B, p, z, θ⟩ := d
  dsimp only at *
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · have hh' : HasLawOn P h (gffLaw U m) :=
      ⟨hh.1, hh.2.trans (ite_eq_right hU : (Background.proper U m).law = gffLaw U m)⟩
    filter_upwards [ae_proper hp hq hG hF h1 hU h3 h2 hh' hs (Q := fun e =>
      (∀ i, Nice (e i) ∧ Mode p (e i)) ∧ ∀ i j, PairRule (pos (e i) (z i)) (pos (e j) (z j))) hQ]
      with x hx
    refine ⟨hx.1, fun T hT => ?_⟩
    obtain ⟨e, ⟨h4, h5⟩, h6⟩ := hx.2 T hT
    exact ⟨e, h4, h5, h6⟩
  · rw [show plaw p = P.map h from hh.2.symm] at hQ
    filter_upwards [ae_of_ae_map hh.1 hQ, ae_all_iff.2 fun i => sample_read hF (hs i)] with x h1 h2
    choose j hj using h2
    refine ⟨fun i => ?_, fun T _ => ⟨_, h1.1, h1.2, fun i q _ => ?_⟩⟩
    · show N28_2Fin.Fine (around ⊤ (z i)) (γ x i)
      rw [hj i]; exact (h1.1 i).1.fine (j i) (z i)
    · show _ = N25_6Fin.posAt (around ⊤ (z i)) (γ x i) q
      rw [hj i, (h1.1 i).1.posAt]

end IGBlueprint.Lib.N30_1Fin
