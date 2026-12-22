import IGBlueprint.Lib.N52_1FinDefs
import IGBlueprint.Lib.N52_1FinNull
import IGBlueprint.Lib.N27_4FinBank

/-!
# Node 52.1: contacts on the rim of a pocket are not seen from the pocket

`blind_of_bank`: let `W` map the half-plane onto a pocket with a proper simple rim, let `c` be the rim near `c p.1` and let `d`
run in the closed pocket. If the pairs of `C` near `p` are images of a real null set, then `Blind C c d p`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open QuantumZipper (Hbar)

namespace IGBlueprint.Lib.N52_1Fin

open IGBlueprint IGBlueprint.Lib.N27_4Fin

variable {W : ℂ → ℂ} {σ : ℝ → ℂ}

/-- A point of the closed half-plane is near `x` when its image is near `W x`. -/
theorem bank_pull (h : Banked W σ) {x : ℂ} (hx : x ∈ Hbar) : comap W (𝓝 (W x)) ⊓ 𝓟 Hbar ≤ 𝓝 x := by
  set l := comap W (𝓝 (W x)) ⊓ 𝓟 Hbar with hl
  have hW : Tendsto W l (𝓝 (W x)) := tendsto_comap.mono_left inf_le_left
  have hb : ∃ R : ℝ, ∀ᶠ z in l, z ∈ closedBall (0 : ℂ) R ∩ Hbar := by
    have h1 := h.far.eventually (eventually_gt_atTop (‖W x‖ + 1))
    rw [eventually_inf_principal] at h1
    obtain ⟨R, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
    refine ⟨R, ?_⟩
    have h2 : ∀ᶠ z in l, ‖W z‖ < ‖W x‖ + 1 := hW.norm.eventually (gt_mem_nhds (lt_add_one _))
    have h3 : ∀ᶠ z in l, z ∈ Hbar := (eventually_principal.2 fun _ h => h).filter_mono inf_le_right
    filter_upwards [h2, h3] with z h4 h5
    refine ⟨mem_closedBall_zero_iff.2 ?_, h5⟩
    by_contra h6
    exact absurd (hR.2 (show z ∈ {x | R ≤ ‖x‖} from (not_le.1 h6).le) h5) (not_lt.2 h4.le)
  obtain ⟨R, hR⟩ := hb
  have hcl : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
  refine ((isCompact_closedBall (0 : ℂ) R).inter_right hcl).le_nhds_of_unique_clusterPt hR fun y hy hcy => ?_
  refine bank_inj h hy.2 hx ?_
  have h1 : Tendsto W (𝓝 y ⊓ l) (𝓝 (W y)) := (h.cont y hy.2).mono_left (inf_le_inf_left _ inf_le_right)
  have : NeBot (𝓝 y ⊓ l) := hcy
  exact tendsto_nhds_unique h1 (hW.mono_left inf_le_right)

theorem bank_closed (h : Banked W σ) : IsClosed (W '' Hbar) := by
  refine isClosed_iff_clusterPt.2 fun w hw => ?_
  have hcl : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
  -- a compact part of the half-plane is enough
  have h1 := h.far.eventually (eventually_gt_atTop (‖w‖ + 1))
  rw [eventually_inf_principal] at h1
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1 h1
  have hK : IsCompact (W '' (closedBall (0 : ℂ) R ∩ Hbar)) :=
    ((isCompact_closedBall (0 : ℂ) R).inter_right hcl).image_of_continuousOn (h.cont.mono inter_subset_right)
  have h2 : w ∈ closure (W '' (closedBall (0 : ℂ) R ∩ Hbar)) := by
    rw [mem_closure_iff_clusterPt]
    refine ClusterPt.mono ?_ (le_refl _) |> fun h : ClusterPt w (𝓟 (W '' (closedBall (0 : ℂ) R ∩ Hbar))) => h
    rw [← mem_closure_iff_clusterPt, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨z, hz, rfl⟩, h3⟩ := Metric.mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hw) (min ε 1) (lt_min hε one_pos)
    refine ⟨W z, ⟨z, ⟨mem_closedBall_zero_iff.2 ?_, hz⟩, rfl⟩, h3.trans_le (min_le_left _ _)⟩
    by_contra h6
    have h4 := hR (show z ∈ {x | R ≤ ‖x‖} from (not_le.1 h6).le) hz
    have h5 : ‖W z‖ ≤ ‖w‖ + dist w (W z) := by
      rw [dist_eq_norm]
      calc ‖W z‖ = ‖w - (w - W z)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    linarith [h3.trans_le (min_le_right ε 1)]
  exact image_mono inter_subset_right (hK.isClosed.closure_eq ▸ h2)

theorem ball_inter_half {z : ℂ} (hz : z ∈ Hbar) (h : z ∉ QuantumZipper.H) : z = (z.re : ℂ) := by
  have h1 : (0 : ℝ) ≤ z.im := hz
  have h2 : ¬ 0 < z.im := h
  exact Complex.ext (by simp) (by simpa using le_antisymm (not_lt.1 h2) h1)

theorem blind_of_bank (hW : Banked W σ) {C : Set (ℝ × ℝ)} {c d : ℝ → ℂ} {p : ℝ × ℝ} {N : Set ℝ}
    (hN : volume N = 0) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hrim : ∀ δ, 0 < δ → δ < δ₀ → ∃ ε > 0, range σ ∩ ball (c p.1) ε ⊆ c '' {u | |u - p.1| < δ})
    (hmem : ∀ v, |v - p.2| < δ₀ → d v ∈ W '' Hbar)
    (hc : ContinuousOn c {u | |u - p.1| ≤ δ₀}) (hd : ContinuousOn d {v | |v - p.2| ≤ δ₀})
    (hC : ∀ q : ℝ × ℝ, |q.1 - p.1| ≤ δ₀ → |q.2 - p.2| ≤ δ₀ → (q ∈ C ↔ c q.1 = d q.2))
    (hit : ∀ q ∈ C, |q.1 - p.1| ≤ δ₀ → |q.2 - p.2| ≤ δ₀ → ∃ x ∈ N, c q.1 = W ((x : ℝ) : ℂ)) :
    Blind C c d p := by
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' => ?_⟩
  obtain ⟨ε, hε, hsub⟩ := hrim δ hδ hδ'
  refine ⟨ε, hε, fun M hM hMc hav ⟨v, hv, hvM⟩ x₀ r q hr hq hqc hqM => ?_⟩
  have hU : IsOpen (W '' QuantumZipper.H) := N3_2.open_upper_image hW.hol hW.inj
  have hF := bank_closed hW
  have hHb : ∀ {z : ℂ}, z ∈ QuantumZipper.H → z ∈ Hbar := fun {z} (hz : 0 < z.im) => (hz.le : 0 ≤ z.im)
  have hbd : ∀ w ∈ M, w ∈ W '' Hbar → w ∈ W '' QuantumZipper.H := by
    rintro _ hwM ⟨z, hz, rfl⟩
    by_cases hz' : z ∈ QuantumZipper.H
    · exact ⟨z, hz', rfl⟩
    · exfalso
      rw [ball_inter_half hz hz'] at hwM
      obtain ⟨u, hu, he⟩ := hsub ⟨hW.bd z.re, hM hwM⟩
      exact hav u hu (he ▸ hwM)
  have hMU : M ⊆ W '' QuantumZipper.H := by
    refine hMc.subset_left_of_subset_union hU hF.isOpen_compl ?_ (fun w hw => ?_)
      ⟨d v, hvM, hbd _ hvM (hmem v (hv.trans hδ'))⟩
    · exact disjoint_compl_right.mono_left (image_mono fun z hz => hHb hz)
    · by_cases h : w ∈ W '' Hbar
      · exact Or.inl (hbd w hw h)
      · exact Or.inr h
  -- the map read in the half-plane
  have hoH : IsOpen QuantumZipper.H := QuantumZipper.isOpen_H
  set G := (QuantumZipper.CA.univalentOPH hoH hW.hol hW.inj).symm with hG
  have hGd : DifferentiableOn ℂ G (W '' QuantumZipper.H) :=
    QuantumZipper.CA.differentiableOn_univalentOPH_symm hoH hW.hol hW.inj
  have hGW : ∀ z ∈ QuantumZipper.H, G (W z) = z := fun z hz =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply hoH hW.hol hW.inj hz
  have hG' : ∀ w ∈ W '' QuantumZipper.H, G w ∈ QuantumZipper.H ∧ W (G w) = w := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hGW z hz]; exact ⟨hz, rfl⟩
  have hqU : MapsTo q (QuantumZipper.H ∩ ball (x₀ : ℂ) r) (W '' QuantumZipper.H) := fun z hz => hMU (hqM hz)
  -- the contacts in the closed box
  set E : Set ℂ := c '' (Prod.fst '' {y : ℝ × ℝ | (|y.1 - p.1| ≤ δ ∧ |y.2 - p.2| ≤ δ) ∧ c y.1 = d y.2}) with hE
  have hbox : IsCompact {y : ℝ × ℝ | |y.1 - p.1| ≤ δ ∧ |y.2 - p.2| ≤ δ} := by
    have : {y : ℝ × ℝ | |y.1 - p.1| ≤ δ ∧ |y.2 - p.2| ≤ δ} = closedBall p.1 δ ×ˢ closedBall p.2 δ := by
      ext y; simp [Real.dist_eq]
    rw [this]; exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcb : ContinuousOn (fun y : ℝ × ℝ => c y.1) {y : ℝ × ℝ | |y.1 - p.1| ≤ δ ∧ |y.2 - p.2| ≤ δ} :=
    hc.comp continuousOn_fst fun y hy => hy.1.trans hδ'.le
  have hdb : ContinuousOn (fun y : ℝ × ℝ => d y.2) {y : ℝ × ℝ | |y.1 - p.1| ≤ δ ∧ |y.2 - p.2| ≤ δ} :=
    hd.comp continuousOn_snd fun y hy => hy.2.trans hδ'.le
  have hEc : IsCompact E := by
    have h1 : IsCompact {y : ℝ × ℝ | (|y.1 - p.1| ≤ δ ∧ |y.2 - p.2| ≤ δ) ∧ c y.1 = d y.2} := by
      have h2 := (hcb.sub hdb).preimage_isClosed_of_isClosed hbox.isClosed (isClosed_singleton (x := (0 : ℂ)))
      refine hbox.of_isClosed_subset ?_ (fun y hy => hy.1)
      convert h2 using 1
      ext y
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact and_congr_right fun _ => sub_eq_zero.symm
    refine (h1.image_of_continuousOn continuousOn_fst).image_of_continuousOn ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hc _ (hy.1.1.trans hδ'.le)).mono (by rintro _ ⟨y', hy', rfl⟩; exact hy'.1.1.trans hδ'.le)
  have hEN : ∀ w ∈ E, ∃ x ∈ N, w = W ((x : ℝ) : ℂ) := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have h1 := hy.1.1.trans hδ'.le
    have h2 := hy.1.2.trans hδ'.le
    exact hit y ((hC y h1 h2).2 hy.2) h1 h2
  -- a countable union of compact sets
  have hcov : {x : ℝ | |x - x₀| < r ∧ q x ∈ c '' (Prod.fst '' Near C p δ)} ⊆
      ⋃ n : ℕ, {x : ℝ | |x - x₀| ≤ r * (1 - 1 / ((n : ℝ) + 2)) ∧ q x ∈ E} := by
    rintro x ⟨hx, _, ⟨y, ⟨hy, h1, h2⟩, rfl⟩, h3⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - |x - x₀|))
    have h4 : 0 < r - |x - x₀| := sub_pos.2 hx
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · have h5 : r < n * (r - |x - x₀|) := (div_lt_iff₀ h4).1 hn
      have h6 : r * (1 / ((n : ℝ) + 2)) ≤ r - |x - x₀| := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
      linarith
    · rw [← h3]
      exact ⟨_, ⟨y, ⟨⟨h1.le, h2.le⟩, (hC y (h1.trans hδ').le (h2.trans hδ').le).1 hy⟩, rfl⟩, rfl⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n => ?_)
  set r' := r * (1 - 1 / ((n : ℝ) + 2)) with hr'
  have hrr : r' < r := by
    have : 0 < r * (1 / ((n : ℝ) + 2)) := by positivity
    rw [hr']; linarith
  have hb : ∀ x : ℝ, |x - x₀| ≤ r' → (x : ℂ) ∈ Hc ∩ ball (x₀ : ℂ) r := fun x hx =>
    ⟨by show (0 : ℝ) ≤ ((x : ℝ) : ℂ).im; simp, by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hx.trans_lt hrr⟩
  have hKc : IsCompact {x : ℝ | |x - x₀| ≤ r' ∧ q x ∈ E} := by
    have h1 : ContinuousOn (fun x : ℝ => q x) {x : ℝ | |x - x₀| ≤ r'} :=
      hqc.comp Complex.continuous_ofReal.continuousOn fun x hx => hb x hx
    have h2 : {x : ℝ | |x - x₀| ≤ r'} = closedBall x₀ r' := by ext x; simp [Real.dist_eq]
    have h3 := h1.preimage_isClosed_of_isClosed (by rw [h2]; exact isClosed_closedBall) hEc.isClosed
    exact (h2 ▸ isCompact_closedBall x₀ r' : IsCompact {x : ℝ | |x - x₀| ≤ r'}).of_isClosed_subset h3 fun x hx => hx.1
  refine null_half (q := G ∘ q) hr (hGd.comp hq hqU) (fun z hz => (hG' _ (hqU hz)).1) hN hKc
    (fun t ht => ht.1.trans_lt hrr) fun t ht => ?_
  obtain ⟨x, hx, he⟩ := hEN _ ht.2
  refine ⟨x, hx, ?_⟩
  have h1 : Tendsto q (𝓝[QuantumZipper.H ∩ ball (x₀ : ℂ) r] (t : ℂ)) (𝓝 (q t)) :=
    ((hqc _ (hb t ht.1)).mono fun z hz => ⟨hHb hz.1, hz.2⟩)
  refine Tendsto.mono_right ?_ (bank_pull hW (show ((x : ℝ) : ℂ) ∈ Hbar by show (0 : ℝ) ≤ ((x : ℝ) : ℂ).im; simp))
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · rw [← he]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hG' _ (hqU hz)).2.symm
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact hHb (hG' _ (hqU hz)).1

end IGBlueprint.Lib.N52_1Fin
