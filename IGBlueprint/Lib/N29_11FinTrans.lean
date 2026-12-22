import IGBlueprint.Lib.N29_11FinPlane
import IGBlueprint.Lib.N29_11FinStop

/-!
# Node 29.11: proper domains

`proper_sample`: the maximal ray of a sample is fine and its stopped traces are read from the local
field by the plane maps. `ae_few_local`: hence any two stopped traces cross at most once
(plane theorem `ae_few`, transferred by `ae_local`). `proper_few`: the count for the full rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_11Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ}

theorem proper_sample (hk : flowing k) (hG : PlaneGraph (sd k)) {z : ℂ} {c : ℝ} {m' : ℂ → ℝ}
    (hU : properData (around U z) m') {h : Ω → Fld U} {γ : Ω → Ray}
    (hs : HasLawOn P (fun x => (γ x, moveField (around U z) z c (h x)))
      (maximal (sd k) (around U z) m')) :
    ∀ᵐ x ∂P, Rg (sd k) (around U z) (γ x) ∧ Fine (around U z) (γ x) ∧
      ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around U z) →
        lg hk hG (cw a) (cw b) (reduceField (sd k).r
          (restrictField (cw b) (moveField (around U z) z c (h x)))) =
          (Ray.stop (around U z) (cw a) (γ x)).exitPath (cw a) := by
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  have h1 := N25_1Fin.rg_proper E hs
  have h2 : ∀ᵐ x ∂P, ∀ n, (γ x n).ordinaryTo (Ray.endTime (around U z) (γ x) n) := by
    have h3 : ∀ᵐ y ∂maximal (sd k) (around U z) m', ∀ n,
        (y.1 n).ordinaryTo (Ray.endTime (around U z) y.1 n) := ae_all_iff.2 fun n => by
      have h5 := (N23_1Fin.n23_1 (sd k) (good hk) hk.2).2.1 _ (exhauster (around U z) n) _ hU
        (E.ex.1 n).1
      rw [← (E.max.2.2 n).2] at h5
      exact ae_of_ae_map (E.max.2.2 n).1 h5
    rw [← hs.2] at h3
    exact ae_of_ae_map hs.1 h3
  have h3 : ∀ᵐ x ∂P, ∀ a b, Pr (cw a) (cw b) → insideCompactly (cw b) (around U z) →
      lg hk hG (cw a) (cw b) (reduceField (sd k).r
        (restrictField (cw b) (moveField (around U z) z c (h x)))) =
        (Ray.stop (around U z) (cw a) (γ x)).exitPath (cw a) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases h : Pr (cw a) (cw b) ∧ insideCompactly (cw b) (around U z)
    · have hW : exitWindow (cw a) (around U z) := ⟨h.1.1, h.1.2.1, h.1.2.2.2.1.1,
        h.1.2.2.2.1.2.trans (subset_closure.trans h.2.2)⟩
      have h4 := N25_1Fin.law_stop E hs hW
      have h5 := ae_exit_local hk hG hU h.1 h.2
      rw [← h4.2] at h5
      exact (ae_of_ae_map h4.1 h5).mono fun _ h6 _ _ => h6
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [h1, h2, h3] with x y1 y2 y3
  exact ⟨y1, ⟨walks_of_rg y1, y2, y1.ex.2⟩, y3⟩

/-- Two translated windows together. -/
def uw (z : Fin 2 → ℂ) (B : Fin 2 → Window) : Window :=
  ⟨⋃ i, (fun w => w - z i) ⁻¹' points (B i), isOpen_iUnion fun i =>
    (B i).isOpen.preimage (continuous_id.sub continuous_const)⟩

theorem maps_uw (z : Fin 2 → ℂ) (B : Fin 2 → Window) (i : Fin 2) :
    ∀ w ∈ points (B i), w + z i ∈ points (uw z B) := fun w hw =>
  mem_iUnion.2 ⟨i, by show w + z i - z i ∈ points (B i); rwa [add_sub_cancel_right]⟩

theorem inside_uw {z : Fin 2 → ℂ} {B : Fin 2 → Window}
    (h : ∀ i, insideCompactly (B i) (around U (z i))) : insideCompactly (uw z B) U := by
  have h1 : closure (points (uw z B)) ⊆ ⋃ i, (fun w => w + z i) '' closure (points (B i)) := by
    refine closure_minimal (iUnion_subset fun i w hw => mem_iUnion.2 ⟨i, w - z i,
      subset_closure (show w - z i ∈ points (B i) from hw), sub_add_cancel _ _⟩) ?_
    exact isClosed_iUnion_of_finite fun i =>
      ((h i).1.image (continuous_id.add continuous_const)).isClosed
  refine ⟨(isCompact_iUnion fun i => (h i).1.image (continuous_id.add continuous_const)
    ).of_isClosed_subset isClosed_closure h1, h1.trans (iUnion_subset fun i => ?_)⟩
  rintro _ ⟨w, hw, rfl⟩
  exact N25_1Fin.mem_around.1 ((h i).2 hw)

/-- **Stopped traces cross at most once**, read from the field of a proper window. -/
theorem ae_few_local (h27 : Frozen27_5) (h28 : Frozen28_2) (h29 : Frozen29_2) (hk : flowing k)
    (hG : PlaneGraph (sd k)) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (hU : Greenian U)
    (hm : Harmonic (points U) m) (a b : Fin 2 → Finset (ℕ × ℕ)) (hP : ∀ i, Pr (cw (a i)) (cw (b i)))
    (hI : ∀ i, insideCompactly (cw (b i)) (around U (z i))) :
    ∀ᵐ h ∂gffLaw U m,
      let c := fun i => lg hk hG (cw (a i)) (cw (b i)) (reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) h)))
      Few (z 0) (z 1) (c 0) (c 1) := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have hr := N21_2.seed_r_pos (good hk)
  set O := uw z fun i => cw (b i)
  have hO : insideCompactly O U := inside_uw hI
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hne : (points O).Nonempty :=
    ⟨0 + z 0, maps_uw z _ 0 0 ((hP 0).2.2.2.1.2 (subset_closure (hP 0).1))⟩
  have key : ∀ᵐ h ∂plaw (sd k), Few (z 0) (z 1)
      (lg hk hG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ 0 * (sd k).σ) (pf k O h)))
      (lg hk hG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ 1 * (sd k).σ) (pf k O h))) := by
    filter_upwards [ae_few h27 h28 h29 hk hF (θ 0) (θ 1) (z 0) (z 1), ae_ray hk hF (θ 0) (z 0),
      ae_ray hk hF (θ 1) (z 1), ae_plane_local hk hG hF (θ 0) (z 0),
      ae_plane_local hk hG hF (θ 1) (z 1)] with h h1 h2 h3 h4 h5
    have e : ∀ i, rd k (cw (b i)) (z i) (θ i * (sd k).σ) (pf k O h) =
        (nf (sd k).r (z i) (θ i * (sd k).σ) h).part (cw (b i)) := fun i => by
      rw [part_nf hr]
      exact rd_pf hk hne le_top le_top (maps_top (z i)) (maps_uw z _ i) h
    rw [e 0, e 1, h4 _ _ (hP 0), h5 _ _ (hP 1)]
    exact few_of_full (stp_of_nice h2 _) (stp_of_nice h3 _) h1
  filter_upwards [ae_local hk hU hm hO hne (p := fun H => Few (z 0) (z 1)
      (lg hk hG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ 0 * (sd k).σ) H))
      (lg hk hG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ 1 * (sd k).σ) H))) key] with h h1
  have e : ∀ i, rd k (cw (b i)) (z i) (θ i * (sd k).σ) (pf k O h) = reduceField (sd k).r
      (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) h)) := fun i =>
    rd_pf hk hne hOU (subset_closure.trans (hI i).2) around_maps (maps_uw z (fun i => cw (b i)) i) h
  rw [e 0, e 1] at h1
  exact h1

/-- **Two rays of one proper field cross at most once.** -/
theorem proper_few (h27 : Frozen27_5) (h28 : Frozen28_2) (h29 : Frozen29_2) (hk : flowing k)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (hU : Greenian U) (hUt : U ≠ ⊤) (hc : IsConnected (points U))
    (hm : Harmonic (points U) m) {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}
    (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) (sd k) P (z i) (θ i) h fun x => γ x i) :
    ∀ᵐ x ∂P, ((Passage.fromRay U (z 0) (γ x 0) (sd k) (θ 0) 0).crossPairs
      (Passage.fromRay U (z 1) (γ x 1) (sd k) (θ 1) 0)).encard ≤ 1 := by
  have hG := (graph28_3 h27 h28 hk).1
  have hS : ∀ i, HasLawOn P
      (fun x => (γ x i, moveField (around U (z i)) (z i) (θ i * (sd k).σ) (h x)))
      (maximal (sd k) (around U (z i)) fun w => m (w + z i) + θ i * (sd k).σ) := fun i => by
    have h1 := (hs i).2.2
    dsimp only at h1
    rw [ite_eq_right (show ¬ (Background.proper U m).U = ⊤ from hUt)] at h1
    exact h1
  have h1 : ∀ᵐ x ∂P, ∀ i, _ := ae_all_iff.2 fun i => proper_sample hk hG
    (N30_2Around.properData_around (θ i * (sd k).σ) hU hUt hc hm (hs i).1) (hS i)
  have h2 : ∀ᵐ g ∂gffLaw U m, ∀ a b : Fin 2 → Finset (ℕ × ℕ), (∀ i, Pr (cw (a i)) (cw (b i))) →
      (∀ i, insideCompactly (cw (b i)) (around U (z i))) →
      let c := fun i => lg hk hG (cw (a i)) (cw (b i)) (reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) g)))
      Few (z 0) (z 1) (c 0) (c 1) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : (∀ i, Pr (cw (a i)) (cw (b i))) ∧
        ∀ i, insideCompactly (cw (b i)) (around U (z i))
    · exact (ae_few_local h27 h28 h29 hk hG z θ hU hm a b hab.1 hab.2).mono fun _ h _ _ => h
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hab
  rw [← hh.2] at h2
  filter_upwards [h1, ae_of_ae_map hh.1 h2] with x h3 h4
  have hloc : ∀ i, ∀ s ∈ N25_6Fin.Alive (around U (z i)) (γ x i),
      LocArc (N25_6Fin.posAt (around U (z i)) (γ x i)) s := fun i s hs => by
    have hp : IsPath (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0) := (h3 i).2.1.isPath
    refine LocArc.shiftBy (locArc_of (hp.arc s hs)) (-z i) ?_
    filter_upwards [(isOpen_alive (h3 i).2.1.walks).mem_nhds hs] with r hr
    rw [(h3 i).2.1.pos_eq hr, add_neg_cancel_right]
  rw [encard_le_one_iff]
  rintro ⟨s, t⟩ ⟨s', t'⟩ hq hq'
  -- a stopped trace which sees both times
  have hsee : ∀ (i : Fin 2) (u u' : ℝ), u ∈ N25_6Fin.Alive (around U (z i)) (γ x i) →
      u' ∈ N25_6Fin.Alive (around U (z i)) (γ x i) → ∃ a b, Pr (cw a) (cw b) ∧
        insideCompactly (cw b) (around U (z i)) ∧ ∃ e T, u < T ∧ u' < T ∧
        Stp e T (lg hk hG (cw a) (cw b) (reduceField (sd k).r
          (restrictField (cw b) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) (h x))))) ∧
        ∀ v < T, v ∈ N25_6Fin.Alive (around U (z i)) (γ x i) → Germ (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0).pos (pos e (z i)) v v :=
    fun i u u' hu hu' => by
      have hv : max u u' ∈ N25_6Fin.Alive (around U (z i)) (γ x i) := by
        rcases max_choice u u' with h | h <;> rw [h]
        exacts [hu, hu']
      obtain ⟨a, b, h5, h6, T, h7, h8, h9⟩ := stop_facts (h3 i).1 (h3 i).2.1 hv (hloc i)
      refine ⟨a, b, h5, h6, _, T, (le_max_left _ _).trans_lt h7, (le_max_right _ _).trans_lt h7,
        ((h3 i).2.2 a b h5 h6).symm ▸ h8, fun v hvT hva => germ_of_eq ?_⟩
      filter_upwards [Iio_mem_nhds hvT, (isOpen_alive (h3 i).2.1.walks).mem_nhds hva] with r h10 h11
      rw [(h3 i).2.1.pos_eq h11, ← h9 r (le_of_lt h10)]; rfl
  obtain ⟨-, hp, -⟩ := id hq
  obtain ⟨-, hp', -⟩ := id hq'
  have mI : ∀ {i : Fin 2} {u : ℝ}, (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0).localArc u →
      u ∈ N25_6Fin.Alive (around U (z i)) (γ x i) := fun hu => mem_of_mem_nhds (nhds_I hu)
  obtain ⟨a₀, b₀, p₀, i₀, e₀, T₀, l₀, l₀', S₀, G₀⟩ := hsee 0 s s' (mI hp.1) (mI hp'.1)
  obtain ⟨a₁, b₁, p₁, i₁, e₁, T₁, l₁, l₁', S₁, G₁⟩ := hsee 1 t t' (mI hp.2.1) (mI hp'.2.1)
  have h5 := h4 ![a₀, a₁] ![b₀, b₁] (fun i => by fin_cases i; exacts [p₀, p₁])
    (fun i => by fin_cases i; exacts [i₀, i₁])
  have h6 : Few (z 0) (z 1) _ _ := h5
  have h7 := h6 e₀ T₀ e₁ T₁ S₀ S₁
  exact @h7 (s, t)
    ⟨l₀, l₁, XP.germ (G₀ s l₀ (mI hp.1)) (G₁ t l₁ (mI hp.2.1)) (XP.of_cross hq)⟩ (s', t')
    ⟨l₀', l₁', XP.germ (G₀ s' l₀' (mI hp'.1)) (G₁ t' l₁' (mI hp'.2.1)) (XP.of_cross hq')⟩

end IGBlueprint.Lib.N29_11Fin
