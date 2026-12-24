import IGBlueprint.Lib.N78_BtlCel
import IGBlueprint.Lib.N78_BtlWal
import IGBlueprint.Lib.N78_BtlTim
import IGBlueprint.Lib.N29_10FinRun

/-!
# Node 78.1, `TailReads`: the boundary values of a logarithm in a gap

`local_walls`: a univalent logarithm `Φ` on a half disk, off the two lines `f ≤ g`, with one value in their gap, whose exponential has
boundary values `E` on the two paths. On both sides of the centre `E` is read on one line, with a continuous injective time, and
around the centre if `E` is there on one path only and not at infinity.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology Function
open InteractingSLE.WangWu (jordanIn jordanOut)
open QuantumZipper (H)

namespace IGBlueprint.Lib.N78_Btl

open IGBlueprint N29_1 N29_2 N29_5Fin

variable {f g : ℝ → ℂ}

theorem tendsto_exp_of {l : Filter ℂ} {Φ : ℂ → ℂ} {w : ℂ} (hw : w ∈ Diam) (h : Tendsto (fun z => pk (Φ z)) l (𝓝 w)) :
    Tendsto (fun z => pt (Complex.exp (Φ z))) l (𝓝 (pt (Complex.exp (unpk w)))) := by
  have h1 : Tendsto (fun z => unpk (pk (Φ z))) l (𝓝 (unpk w)) :=
    (continuousOn_unpk.continuousAt (isOpen_Diam.mem_nhds hw)).tendsto.comp h
  simp only [unpk_pk] at h1
  exact (OnePoint.continuous_coe.tendsto _).comp ((Complex.continuous_exp.tendsto _).comp h1)

theorem tendsto_pole_of {l : Filter ℂ} {Φ : ℂ → ℂ} (h : Tendsto (fun z => pk (Φ z)) l (𝓝 1)) :
    Tendsto (fun z => pt (Complex.exp (Φ z))) l (𝓝 pole) := by
  have h1 : Tendsto (fun z => pk (Φ z)) l (𝓝[Diam] 1) := tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun z => pk_mem _⟩
  have h2 := tendsto_unpk_one.comp h1
  simp only [Function.comp_def, unpk_pk] at h2
  have h3 : Tendsto (fun z => Complex.exp (Φ z)) l (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simpa only [Complex.norm_exp, Function.comp_def] using Real.tendsto_exp_atTop.comp h2
  exact OnePoint.tendsto_coe_infty.comp (by rwa [coclosedCompact_eq_cocompact])

theorem tendsto_zero_of {l : Filter ℂ} {Φ : ℂ → ℂ} (h : Tendsto (fun z => pk (Φ z)) l (𝓝 (-1))) :
    Tendsto (fun z => pt (Complex.exp (Φ z))) l (𝓝 (pt 0)) := by
  have h1 : Tendsto (fun z => pk (Φ z)) l (𝓝[Diam] (-1)) := tendsto_nhdsWithin_iff.2 ⟨h, Eventually.of_forall fun z => pk_mem _⟩
  have h2 := tendsto_unpk_neg_one.comp h1
  simp only [Function.comp_def, unpk_pk] at h2
  have h3 : Tendsto (fun z => Complex.exp (Φ z)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Complex.norm_exp, Function.comp_def] using Real.tendsto_exp_atBot.comp h2
  exact (OnePoint.continuous_coe.tendsto _).comp h3

instance neBot_half (s : ℝ) : NeBot (𝓝[H] (s : ℂ)) := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  show (s : ℂ) ∈ closure {z : ℂ | 0 < z.im}
  rw [Complex.closure_setOfPred_lt_im]; simp

theorem local_walls (hP : Pair f g) {Φ : ℂ → ℂ} {E : ℝ → Sph} {x r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ Φ (H ∩ ball (x : ℂ) r)) (hi : InjOn Φ (H ∩ ball (x : ℂ) r))
    (hoff : ∀ z ∈ H ∩ ball (x : ℂ) r, Complex.exp (Φ z) ∉ Complex.exp '' range f ∧ Complex.exp (Φ z) ∉ Complex.exp '' range g)
    {z₀ : ℂ} (hz₀ : z₀ ∈ H ∩ ball (x : ℂ) r) (hg₀ : Φ z₀ ∈ Gap f g)
    (hE : ∀ s ∈ Ioo (x - r) (x + r), Tendsto (fun z => pt (Complex.exp (Φ z))) (𝓝[H] (s : ℂ)) (𝓝 (E s)))
    (hon : ∀ s ∈ Ioo (x - r) (x + r), ∀ w : ℂ, E s = pt w → w ∈ Complex.exp '' range f ∨ w ∈ Complex.exp '' range g)
    (h0 : E x ≠ pt 0) :
    ∃ ε > 0, ε ≤ r ∧ (Seen f E (Ioo (x - ε) x) ∨ Seen g E (Ioo (x - ε) x)) ∧ (Seen f E (Ioo x (x + ε)) ∨ Seen g E (Ioo x (x + ε))) ∧
      (E x ≠ pole → (∀ w : ℂ, E x = pt w → w ∈ Complex.exp '' range f → w ∈ Complex.exp '' range g → False) →
        Seen f E (Ioo (x - ε) (x + ε)) ∨ Seen g E (Ioo (x - ε) (x + ε))) := by
  obtain ⟨s₀, s₁, t₀, t₁, hC, hin, -⟩ := exists_cell hP.lf hP.lg hP.lo hg₀
  obtain ⟨φ, hφ⟩ := exists_disk hC hP.lf hP.lg hP.lo hP.hi
  have hconv : IsPreconnected (H ∩ ball (x : ℂ) r) :=
    ((convex_halfSpace_im_gt 0).inter (convex_ball _ _)).isPreconnected
  -- the image stays in the gap
  have hsub : Φ '' (H ∩ ball (x : ℂ) r) ⊆ Gap f g := by
    have hc := hconv.image Φ hd.continuousOn
    obtain ⟨u1, u2, u3, u4, -⟩ := hP.lf.sides'
    obtain ⟨v1, v2, v3, v4, -⟩ := hP.lg.sides'
    refine subset_inter (hc.subset_left_of_subset_union u1 u2 u3 ?_ ⟨_, mem_image_of_mem _ hz₀, hg₀.1⟩)
      (hc.subset_right_of_subset_union v1 v2 v3 ?_ ⟨_, mem_image_of_mem _ hz₀, hg₀.2⟩)
    · rintro _ ⟨v, hv, rfl⟩; rw [u4]; exact fun q => (hoff v hv).1 (mem_image_of_mem _ q)
    · rintro _ ⟨v, hv, rfl⟩; rw [v4]; exact fun q => (hoff v hv).2 (mem_image_of_mem _ q)
  have hm : ∀ z ∈ H ∩ ball (x : ℂ) r, pk (Φ z) ∈ jordanIn (loop f g s₀ s₁ t₀ t₁) := fun z hz => by
    have h1 := (hconv.image Φ hd.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ hz₀) hsub (mem_image_of_mem _ hz)
    rwa [hC.comp_eq hP.lf hP.lg hP.lo hin] at h1
  -- no accumulation inside
  have hcl : ∀ s ∈ Ioo (x - r) (x + r), ∀ w ∈ jordanIn (loop f g s₀ s₁ t₀ t₁), ¬ MapClusterPt w (𝓝[H] (s : ℂ)) (fun z => pk (Φ z)) := by
    intro s hs w hw hcw
    obtain ⟨u, hu, rfl⟩ := hC.inside_gap hP.lf hP.lg hP.lo hw
    obtain ⟨l, hl, hlt⟩ := mapClusterPt_iff_ultrafilter.1 hcw
    have h1 := tendsto_exp_of (pk_mem u) hlt
    rw [unpk_pk] at h1
    have h2 := tendsto_nhds_unique ((hE s hs).mono_left hl) h1
    exact (hon s hs _ h2).elim (hP.gap_off hu).1 (hP.gap_off hu).2
  obtain ⟨ε₀, hε₀, hεr, P, hPc, hPi, hPl⟩ := boundary_path hφ hC.inside_Diam hr hd hi hm hcl
  obtain ⟨ε, hε, hεε, h1, h2, h3⟩ := wall_times hC hP.lf hP.lg hε₀ hPc hPi fun s hs => (hPl s hs).1
  have hin' : ∀ s ∈ Ioo (x - ε₀) (x + ε₀), s ∈ Ioo (x - r) (x + r) := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hval : ∀ s ∈ Ioo (x - ε₀) (x + ε₀), P s ∈ Diam → E s = pt (Complex.exp (unpk (P s))) := fun s hs hD =>
    tendsto_nhds_unique (hE s (hin' s hs)) (tendsto_exp_of hD (hPl s hs).2)
  have conv : ∀ {k : ℝ → ℂ} {S : Set ℝ}, S ⊆ Ioo (x - ε₀) (x + ε₀) → Runs k P S → Seen k E S := by
    rintro k S hS ⟨σ, c1, c2, c3⟩
    refine ⟨σ, c1, c2, fun s hs => ⟨(c3 s hs).1, ?_⟩⟩
    have h4 : P s = pk (k (lt (σ s))) := by rw [← (c3 s hs).2, lineArc_mid (c3 s hs).1]
    rw [hval s (hS hs) (h4 ▸ pk_mem _), h4, unpk_pk]
  have l1 : Ioo (x - ε) (x + ε) ⊆ Ioo (x - ε₀) (x + ε₀) := Ioo_subset_Ioo (by linarith) (by linarith)
  have hx : x ∈ Ioo (x - ε₀) (x + ε₀) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, hεε.trans hεr, h1.imp (conv ((Ioo_subset_Ioo le_rfl (by linarith)).trans l1)) (conv ((Ioo_subset_Ioo le_rfl (by linarith)).trans l1)),
    h2.imp (conv ((Ioo_subset_Ioo (by linarith) le_rfl).trans l1)) (conv ((Ioo_subset_Ioo (by linarith) le_rfl).trans l1)), fun hp hb => ?_⟩
  -- the two ends
  have hend : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → lineArc f s = lineArc g t → P x ≠ lineArc f s := by
    intro s t hs ht he hPs
    rcases Icc_cases hs with rfl | rfl | hs'
    · rw [lineArc_zero] at hPs
      exact h0 (tendsto_nhds_unique (hE x (hin' x hx)) (tendsto_zero_of (hPs ▸ (hPl x hx).2)))
    · rw [lineArc_one] at hPs
      exact hp (tendsto_nhds_unique (hE x (hin' x hx)) (tendsto_pole_of (hPs ▸ (hPl x hx).2)))
    · have ht' := mem_Ioo_of_Diam ht (he ▸ lineArc_mem hs')
      rw [lineArc_mid hs'] at hPs he
      rw [lineArc_mid ht'] at he
      have h4 := hval x hx (hPs ▸ pk_mem _)
      rw [hPs, unpk_pk] at h4
      exact hb _ h4 ⟨_, mem_range_self _, rfl⟩ ⟨_, mem_range_self (lt t), by rw [pk_injective he]⟩
  exact (h3 (hend hC.s0I hC.t0I hC.opening) (hend hC.s1I hC.t1I hC.closing)).imp (conv l1) (conv l1)

end IGBlueprint.Lib.N78_Btl
