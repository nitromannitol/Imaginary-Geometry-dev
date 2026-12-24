import IGBlueprint.Lib.N78_MvmTxt
import IGBlueprint.Lib.N78_MvaFol
import IGBlueprint.Lib.N78_MvaCls

/-!
# Node 78.1, `MergeTieStep`: joint records

`pair_rec`: two records make one. `same_of`: the values of a record and of a larger one agree at the points of the smaller set (the proof of
`N78_Mva.followStep_of`, which states only what follows for the charts). `cusp_back`, `join_back`: the ties go back to a density with the same values.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N78_Mvm

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mco IGBlueprint.Lib.N78_Mse

variable {q : ℝ} {w : Word} {K Y : Type} [MeasurableSpace K] [MeasurableSpace Y]

/-- **Two records make one.** -/
theorem pair_rec (hJ : JoinReadStep) (hq : flowing q) {F : HField → K} {G : HField → Y} {T : K → Set ℂ} {S : Y → Set ℂ} {g₁ : K → ℂ → ℝ}
    {g₂ : Y → ℂ → ℝ} (R₁ : Rec (w.field q) F T g₁) (R₂ : Rec (w.field q) G S g₂) :
    ∃ g : K × Y → ℂ → ℝ, Rec (w.field q) (fun h => (F h, G h)) (fun y => T y.1 ∪ S y.2) g := by
  have hP : IsProbabilityMeasure (w.field q) := (gff_word q w).1
  obtain ⟨M, k⟩ := kern_pair hJ hq R₁.meas R₂.meas R₁.kern R₂.kern (by filter_upwards [R₁.thin, R₂.thin] with h a b using ⟨a, b⟩)
  obtain ⟨g, hg, -⟩ := rec_of_kern (R₁.meas.prodMk R₂.meas) (S := fun y : K × Y => T y.1 ∪ S y.2) (fun O hO => by
      simp only [disjoint_union_left]
      exact (measurable_fst (R₁.sets O hO)).inter (measurable_snd (R₂.sets O hO)))
    (fun y => by
      rw [show H \ (T y.1 ∪ S y.2) = (H \ T y.1) ∩ (H \ S y.2) from sdiff_inter_sdiff.symm]
      exact (R₁.opens _).inter (R₂.opens _)) k (by
      filter_upwards [R₁.thin, R₂.thin] with h a b using ⟨a.1.union b.1, Attached.union a.2 b.2⟩)
  exact ⟨g, hg⟩

/-- **The values of a record in a larger one.** -/
theorem same_of (hJ : JoinReadStep) (hq : flowing q) {F : HField → K} {G : HField → Y} {T : K → Set ℂ} {S : Y → Set ℂ} {g' : K → ℂ → ℝ}
    {g : Y → ℂ → ℝ} {f : K → Y} (hf : Measurable f) (R₁ : Rec (w.field q) F T g') (R₂ : Rec (w.field q) G S g) (he : ∀ h, G h = f (F h))
    (hs : ∀ h, S (G h) ⊆ T (F h)) :
    ∀ᵐ h ∂w.field q, Same (S (G h)) (T (F h)) (g (G h)) (g' (F h)) ∧ Follows q (S (G h)) (T (F h)) (g (G h)) (g' (F h)) := by
  have hgff := gff_word q w
  have hP : IsProbabilityMeasure (w.field q) := hgff.1
  have hm := N43_5Fin.mean_word q w
  obtain ⟨M, k⟩ := kern_pair hJ hq R₁.meas R₂.meas R₁.kern R₂.kern (by filter_upwards [R₁.thin, R₂.thin] with h a b using ⟨a, b⟩)
  have hM := joint_on (E := univ) R₁.meas MeasurableSet.univ hf (ae_of_all _ fun h _ => he h) R₁.kern k
  have hodd := N43_5Fin.oddStep _ _ _ _ _ _ _ _ hm hgff R₂.kern k
    (N42_1Fin.readSigma_mono_of (f := Prod.snd) measurable_snd (ae_of_all _ fun _ => rfl))
    (R₂.thin.mono fun h a => ⟨subset_union_right, a.2⟩)
  filter_upwards [hM, hodd, R₁.harm, R₂.harm, R₁.int, R₂.int, R₂.thin] with h a b d₁ d₂ e₁ e₂ e
  rw [a (mem_univ _), union_eq_self_of_subset_right (hs h)] at b
  exact ⟨fun φ hd hi hmp s t hc hb x hx => inherit_lim (R₁.opens _) (hs h) d₂ d₁ e₂ e₁ b hd hi hmp hc hb hx,
    follows_of (R₂.opens _) (R₁.opens _) e.2 (hs h) d₂ d₁ e₂ e₁ b⟩

/-! ### Back to the first density -/

variable {T : Set ℂ} {g g' : ℂ → ℝ} {φ : ℂ → ℂ} {a : ℂ → ℝ} {s t v x0 : ℝ} {c₁ c₂ : Curve} {z : Sph}

theorem hasVal_back (h : Same T T g g') (hch : IsChart T φ a) (hc : ContinuousOn φ (H ∪ bar s t))
    (hb : ∀ x ∈ Ioo s t, φ (x : ℂ) ∈ T ∨ (φ (x : ℂ)).im = 0) (hv : HasVal q g' φ a s t v) : HasVal q g φ a s t v := fun x hx => by
  obtain ⟨z₀, -, hd, hi, him, -⟩ := hch
  have h1 := h φ hd hi (fun u hu => connectedComponentIn_subset _ _ (him ▸ mem_image_of_mem φ hu)) s t hc hb x hx
  have h2 := (hv x hx).sub h1
  rw [sub_zero] at h2
  exact h2.congr fun u => by ring

theorem cont_sub (hc : ContinuousOn φ (H ∪ bar s t)) {s' t' : ℝ} (h1 : s ≤ s') (h2 : t' ≤ t) : ContinuousOn φ (H ∪ bar s' t') :=
  hc.mono (union_subset_union_right _ (image_mono (Ioo_subset_Ioo h1 h2)))

theorem cusp_back (h : Same T T g g') (h₁ : c₁.finiteTrace ⊆ T) (h₂ : c₂.finiteTrace ⊆ T) (hc : CuspTie q T g' c₁ c₂ z) : CuspTie q T g c₁ c₂ z := by
  intro φ a hch s x0 t a1 a2 hφ hx hr hr'
  obtain ⟨k, k1, k2⟩ := hc φ a hch s x0 t a1 a2 hφ hx hr hr'
  exact ⟨k, hasVal_back h hch (cont_sub hφ le_rfl a2.le) (fwd_on h₁ hr) k1, hasVal_back h hch (cont_sub hφ a1.le le_rfl) (bwd_on h₂ hr') k2⟩

theorem join_back (h : Same T T g g') (h₁ : c₁.finiteTrace ⊆ T) (h₂ : c₂.finiteTrace ⊆ T) (hc : JoinTie q T g' c₁ c₂ z) : JoinTie q T g c₁ c₂ z := by
  intro φ a hch s x0 t a1 a2 hφ hx
  obtain ⟨hf, hb⟩ := hc φ a hch s x0 t a1 a2 hφ hx
  refine ⟨fun hr hr' => ?_, fun hr hr' => ?_⟩
  · obtain ⟨k, k1, k2⟩ := hf hr hr'
    exact ⟨k, hasVal_back h hch (cont_sub hφ le_rfl a2.le) (fwd_on h₁ hr) k1, hasVal_back h hch (cont_sub hφ a1.le le_rfl) (fwd_on h₂ hr') k2⟩
  · obtain ⟨k, k1, k2⟩ := hb hr hr'
    exact ⟨k, hasVal_back h hch (cont_sub hφ le_rfl a2.le) (bwd_on h₂ hr) k1, hasVal_back h hch (cont_sub hφ a1.le le_rfl) (bwd_on h₁ hr') k2⟩

end IGBlueprint.Lib.N78_Mvm
