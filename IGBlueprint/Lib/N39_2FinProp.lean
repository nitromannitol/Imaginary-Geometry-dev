import IGBlueprint.Lib.N39_2FinTurn

/-!
# Node 39.2: the contact rule in a proper domain

`proper_tn`: almost surely the rule `Tn` holds at all common points of two rays of incongruent angles in one proper domain.
It is the theorem `ae_tn` of the plane, transferred with the local readings of 29.11.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N39_2Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {U : Window} {m : ℂ → ℝ}

/-- The rule for stopped rays with given traces. -/
def Tnc (k D : ℝ) (z w : ℂ) (c c' : Curve) : Prop := ∀ e T e' T', Stp e T c → Stp e' T' c' →
  ∀ s < T, ∀ t < T', pos e z s = pos e' w t → Tn k D (pos e z) (pos e' w) s t

theorem tnc_of_full {D : ℝ} {z w : ℂ} {e e' : PlaneRay} {T T' : ℝ} {c c' : Curve} (h : Stp e T c) (h' : Stp e' T' c')
    (hf : ∀ s t, pos e z s = pos e' w t → Tn k D (pos e z) (pos e' w) s t) : Tnc k D z w c c' := by
  intro d S d' S' hd hd' s h1 t h2 hst
  obtain ⟨g, hg⟩ := hd.iso h z
  obtain ⟨g', hg'⟩ := hd'.iso h' w
  exact Tn.germ (hg s h1) (hg' t h2) (hf _ _ (by rw [(hg s h1).pos, (hg' t h2).pos, hst]))

/-- The rule for stopped traces which are read from the field of a proper window. -/
theorem ae_tnc_local (h27 : Frozen27_5) (h28 : Frozen28_2) (hk : flowing k) (hk' : k ≤ 8 / 3) (hl : lam k = π * chi k)
    (hG : PlaneGraph (sd k)) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (ha : Apart (θ 0) (θ 1)) (hU : Greenian U)
    (hm : Harmonic (points U) m) (a b : Fin 2 → Finset (ℕ × ℕ)) (hP : ∀ i, Pr (cw (a i)) (cw (b i)))
    (hI : ∀ i, insideCompactly (cw (b i)) (around U (z i))) :
    ∀ᵐ h ∂gffLaw U m,
      let c := fun i => lg hk hG (cw (a i)) (cw (b i)) (reduceField (sd k).r
        (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) h)))
      Tnc k (hd k (θ 0) (θ 1)) (z 0) (z 1) (c 0) (c 1) := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 h27 h28 hk
  have hr := N21_2.seed_r_pos (good hk)
  set O := uw z fun i => cw (b i)
  have hO : insideCompactly O U := inside_uw hI
  have hOU : O ≤ U := subset_closure.trans hO.2
  have hne : (points O).Nonempty :=
    ⟨0 + z 0, maps_uw z _ 0 0 ((hP 0).2.2.2.1.2 (subset_closure (hP 0).1))⟩
  have key : ∀ᵐ h ∂plaw (sd k), Tnc k (hd k (θ 0) (θ 1)) (z 0) (z 1)
      (lg hk hG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ 0 * (sd k).σ) (pf k O h)))
      (lg hk hG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ 1 * (sd k).σ) (pf k O h))) := by
    filter_upwards [ae_tn h27 hk hk' hl hF ha (z 0) (z 1), ae_ray hk hF (θ 0) (z 0),
      ae_ray hk hF (θ 1) (z 1), ae_plane_local hk hG hF (θ 0) (z 0),
      ae_plane_local hk hG hF (θ 1) (z 1)] with h h1 h2 h3 h4 h5
    have e : ∀ i, rd k (cw (b i)) (z i) (θ i * (sd k).σ) (pf k O h) =
        (nf (sd k).r (z i) (θ i * (sd k).σ) h).part (cw (b i)) := fun i => by
      rw [part_nf hr]
      exact rd_pf hk hne le_top le_top (maps_top (z i)) (maps_uw z _ i) h
    rw [e 0, e 1, h4 _ _ (hP 0), h5 _ _ (hP 1)]
    exact tnc_of_full (stp_of_nice h2 _) (stp_of_nice h3 _) h1
  filter_upwards [ae_local hk hU hm hO hne (p := fun H => Tnc k (hd k (θ 0) (θ 1)) (z 0) (z 1)
      (lg hk hG (cw (a 0)) (cw (b 0)) (rd k (cw (b 0)) (z 0) (θ 0 * (sd k).σ) H))
      (lg hk hG (cw (a 1)) (cw (b 1)) (rd k (cw (b 1)) (z 1) (θ 1 * (sd k).σ) H))) key] with h h1
  have e : ∀ i, rd k (cw (b i)) (z i) (θ i * (sd k).σ) (pf k O h) = reduceField (sd k).r
      (restrictField (cw (b i)) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) h)) := fun i =>
    rd_pf hk hne hOU (subset_closure.trans (hI i).2) around_maps (maps_uw z (fun i => cw (b i)) i) h
  rw [e 0, e 1] at h1
  exact h1


/-- **The rule at all common points of two rays of one proper field.** -/
theorem proper_tn (h27 : Frozen27_5) (h28 : Frozen28_2) (hk : flowing k) (hk' : k ≤ 8 / 3) (hl : lam k = π * chi k)
    (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (ha : Apart (θ 0) (θ 1)) (hU : Greenian U) (hUt : U ≠ ⊤)
    (hc : IsConnected (points U)) (hm : Harmonic (points U) m) {h : Ω → Fld U} {γ : Ω → Fin 2 → Ray}
    (hh : HasLawOn P h (gffLaw U m))
    (hs : ∀ i, RaySample (.proper U m) (sd k) P (z i) (θ i) h fun x => γ x i) :
    ∀ᵐ x ∂P, (∀ i, Rg (sd k) (around U (z i)) (γ x i) ∧ Fine (around U (z i)) (γ x i)) ∧
      ∀ s ∈ N25_6Fin.Alive (around U (z 0)) (γ x 0), ∀ t ∈ N25_6Fin.Alive (around U (z 1)) (γ x 1),
        (Passage.fromRay U (z 0) (γ x 0) (sd k) (θ 0) 0).pos s =
          (Passage.fromRay U (z 1) (γ x 1) (sd k) (θ 1) 0).pos t →
        Tn k (hd k (θ 0) (θ 1)) (Passage.fromRay U (z 0) (γ x 0) (sd k) (θ 0) 0).pos
          (Passage.fromRay U (z 1) (γ x 1) (sd k) (θ 1) 0).pos s t := by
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
      Tnc k (hd k (θ 0) (θ 1)) (z 0) (z 1) (c 0) (c 1) := by
    rw [ae_all_iff]; intro a
    rw [ae_all_iff]; intro b
    by_cases hab : (∀ i, Pr (cw (a i)) (cw (b i))) ∧
        ∀ i, insideCompactly (cw (b i)) (around U (z i))
    · exact (ae_tnc_local h27 h28 hk hk' hl hG z θ ha hU hm a b hab.1 hab.2).mono fun _ h _ _ => h
    · exact ae_of_all _ fun _ h1 h2 => absurd ⟨h1, h2⟩ hab
  rw [← hh.2] at h2
  filter_upwards [h1, ae_of_ae_map hh.1 h2] with x h3 h4
  refine ⟨fun i => ⟨(h3 i).1, (h3 i).2.1⟩, fun s hs t ht hst => ?_⟩
  have hloc : ∀ i, ∀ s ∈ N25_6Fin.Alive (around U (z i)) (γ x i),
      LocArc (N25_6Fin.posAt (around U (z i)) (γ x i)) s := fun i s hs => by
    have hp : IsPath (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0) := (h3 i).2.1.isPath
    refine LocArc.shiftBy (locArc_of (hp.arc s hs)) (-z i) ?_
    filter_upwards [(isOpen_alive (h3 i).2.1.walks).mem_nhds hs] with r hr
    rw [(h3 i).2.1.pos_eq hr, add_neg_cancel_right]
  -- a stopped trace which sees the time
  have hsee : ∀ (i : Fin 2) (u : ℝ), u ∈ N25_6Fin.Alive (around U (z i)) (γ x i) →
      ∃ a b, Pr (cw a) (cw b) ∧ insideCompactly (cw b) (around U (z i)) ∧ ∃ e T, u < T ∧
        Stp e T (lg hk hG (cw a) (cw b) (reduceField (sd k).r
          (restrictField (cw b) (moveField (around U (z i)) (z i) (θ i * (sd k).σ) (h x))))) ∧
        Germ (Passage.fromRay U (z i) (γ x i) (sd k) (θ i) 0).pos (pos e (z i)) u u :=
    fun i u hu => by
      obtain ⟨a, b, h5, h6, T, h7, h8, h9⟩ := stop_facts (h3 i).1 (h3 i).2.1 hu (hloc i)
      refine ⟨a, b, h5, h6, _, T, h7, ((h3 i).2.2 a b h5 h6).symm ▸ h8, germ_of_eq ?_⟩
      filter_upwards [Iio_mem_nhds h7, (isOpen_alive (h3 i).2.1.walks).mem_nhds hu] with r h10 h11
      rw [(h3 i).2.1.pos_eq h11, ← h9 r (le_of_lt h10)]; rfl
  obtain ⟨a₀, b₀, p₀, i₀, e₀, T₀, l₀, S₀, G₀⟩ := hsee 0 s hs
  obtain ⟨a₁, b₁, p₁, i₁, e₁, T₁, l₁, S₁, G₁⟩ := hsee 1 t ht
  have h5 := h4 ![a₀, a₁] ![b₀, b₁] (fun i => by fin_cases i; exacts [p₀, p₁])
    (fun i => by fin_cases i; exacts [i₀, i₁])
  have h6 : Tnc k (hd k (θ 0) (θ 1)) (z 0) (z 1) _ _ := h5
  exact Tn.germ G₀ G₁ (h6 e₀ T₀ e₁ T₁ S₀ S₁ s l₀ t l₁ (by rw [G₀.pos, G₁.pos, hst]))

end IGBlueprint.Lib.N39_2Fin
