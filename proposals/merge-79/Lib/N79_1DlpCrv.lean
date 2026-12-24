import IGBlueprint.Lib.N79_1DlpStr
import IGBlueprint.Lib.N79_1HitHitMovedRoot
import IGBlueprint.Lib.N4_6LiftDense
import IGBlueprint.Lib.N4_5ZK

/-!
# Node 79.1, change of coordinates in a pocket: the curves

`curve_corr`: the stage `a` of the pocket, read by `θ` into the strip of `J`, is the beginning of the stopped tail `C`. Both are lifts of line 2 by the
reading map of the grown cut (`N79_1DlsFib.lifts_agree`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N79_1Dlp

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Root79Tail IGBlueprint.Root79Line2
open IGBlueprint.Lib.N79_1RingEdge

/-- A path on an arc has a continuous time on it. -/
theorem lift_time {X : Type*} [TopologicalSpace X] [T2Space X] {F G : ℝ → X} {b p q : ℝ} (hF : ContinuousOn F (Icc 0 b))
    (hG : ContinuousOn G (Icc p q)) (hGi : InjOn G (Icc p q)) (sub : ∀ s ∈ Icc 0 b, F s ∈ G '' Icc p q) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 b) ∧ MapsTo r (Icc 0 b) (Icc p q) ∧ ∀ s ∈ Icc 0 b, G (r s) = F s := by
  have : CompactSpace (Icc p q) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hGe : IsClosedEmbedding ((Icc p q).domRestrict G) := hG.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hGi)
  have hex : ∀ x : Icc 0 b, ∃ y : Icc p q, G y = F x := fun x => by
    obtain ⟨y, hy, e⟩ := sub x x.2
    exact ⟨⟨y, hy⟩, e⟩
  choose φ hφ using hex
  have φc : Continuous φ := by
    refine hGe.isInducing.continuous_iff.2 ?_
    refine (continuousOn_iff_continuous_domRestrict.1 hF).congr fun x => ?_
    exact (hφ x).symm
  refine ⟨fun s => if h : s ∈ Icc 0 b then φ ⟨s, h⟩ else p, ?_, ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp φc).congr fun x => ?_)
    show _ = dite _ _ _
    rw [dite_eq_left x.2]; rfl
  · intro s hs
    show dite _ _ _ ∈ _
    rw [dite_eq_left hs]; exact (φ _).2
  · intro s hs
    show G (dite _ _ _) = _
    rw [dite_eq_left hs]; exact hφ _

variable {I J : AnnularCut} {A B C : Curve} {T T₀ δ : ℝ} {Φ Φc : ℂ → ℂ} {a : Stage}

theorem curve_corr (g : Grown I J A T Φ) (hc : Closes I J Φ Φc) (hB : B.Simple) (hT₀ : T₀ ∈ Ico (0:ℝ) 1) {k : ℝ → ℝ}
    (kc : ContinuousOn k (Icc T₀ 1)) (km : StrictMonoOn k (Icc T₀ 1)) (kI : MapsTo k (Icc T₀ 1) (Icc 0 1)) (k0 : k T₀ = 0)
    (Cs : C.start = J.start true) (Ct : C.trace ⊆ J.strip ∪ J.base)
    (hk : ∀ t ∈ Icc T₀ 1, B.run t = pt (Φc (value (C.run (k t)))))
    (ag : a.generated) (aW : Continuous a.W) (a0 : a.W 0 = 0) (aT : a.life = ⊤)
    {ψ θ : ℂ → ℂ} (θc : ContinuousOn θ (QuantumZipper.Hbar ∩ ball (0:ℂ) δ)) (θm : MapsTo θ (halfDisk δ) (Sr J.modulus))
    (θe : ∀ ζ ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ, Φc (θ ζ) = ψ ζ) (θr : ∀ ζ ∈ ball (0:ℂ) δ, ζ.im = 0 → (θ ζ).re = 0)
    (θ0 : θ 0 = J.force * Complex.I) (off : ∀ ζ ∈ halfDisk δ, ψ ζ ∉ Zt A T) {t₁ : ℝ≥0} (ht₁ : 0 < t₁)
    (inb : ∀ s ≤ t₁, a.η s ∈ QuantumZipper.Hbar ∩ ball (0:ℂ) δ)
    (onB : ∀ s ≤ t₁, ∃ b ∈ Icc T₀ 1, B.run b = pt (ψ (a.η s))) {t : ℝ≥0} (ht : 0 < t) (htt : t ≤ t₁) :
    ∃ u ∈ Ioc (0:ℝ) 1, C.run '' Icc 0 u = (fun z => pt (θ z)) '' a.track t := by
  have mJ : 0 < J.modulus := g.markJ.2.2.2.1
  have ηc : Continuous a.η := N4_5ZK.eta_cont ag
  have η0 : a.η 0 = 0 := ag.1.1
  set γ : ℝ → ℂ := fun s => θ (a.η s.toNNReal) with hγ
  have t1pos : (0:ℝ) < t₁ := ht₁
  have sm : ∀ s ∈ Icc (0:ℝ) t₁, s.toNNReal ≤ t₁ := fun s hs => Real.toNNReal_le_iff_le_coe.2 hs.2
  have γc : ContinuousOn γ (Icc 0 (t₁:ℝ)) :=
    θc.comp (ηc.comp continuous_real_toNNReal).continuousOn fun s hs => inb _ (sm s hs)
  have γm : MapsTo γ (Icc 0 (t₁:ℝ)) (closedStrip J.modulus) := fun s hs => by
    have h1 := inb _ (sm s hs)
    have h2 : 0 ≤ (a.η s.toNNReal).im := h1.1
    rcases h2.lt_or_eq with h3 | h3
    · exact Ioo_subset_Icc_self (θm ⟨h3, h1.2⟩)
    · show (θ (a.η s.toNNReal)).re ∈ Icc 0 J.modulus
      rw [θr _ h1.2 h3.symm]; exact ⟨le_rfl, mJ.le⟩
  have Φv : ∀ s ∈ Icc (0:ℝ) t₁, Φc (γ s) = ψ (a.η s.toNNReal) := fun s hs => θe _ (inb _ (sm s hs))
  -- the time on line 2
  obtain ⟨r, rc, rm, hr⟩ := lift_time (F := fun s => pt (Φc (γ s))) (G := B.run) (b := t₁) (p := T₀) (q := 1)
    (OnePoint.continuous_coe.comp_continuousOn (hc.cont.comp γc γm)) (N79_1Nest.continuousOn_run B _)
    (N79_1Nest.injOn_run hB hT₀.1 le_rfl) (fun s hs => by
      obtain ⟨b, hb, e⟩ := onB _ (sm s hs)
      exact ⟨b, hb, by rw [e, Φv s hs]⟩)
  have I0 : (0:ℝ) ∈ Icc (0:ℝ) t₁ := ⟨le_rfl, t1pos.le⟩
  have T0I : T₀ ∈ Icc T₀ 1 := left_mem_Icc.2 hT₀.2.le
  have vC := N79_1Dls.cont_value (H := C) fun u hu => (N79_1Dls.strip_run g.markJ Ct hu).1
  have C0 : value (C.run 0) = J.force * Complex.I := by rw [show C.run 0 = J.start true from Cs]; rfl
  have γ0 : γ 0 = J.force * Complex.I := by rw [hγ]; simp only [Real.toNNReal_zero, η0]; exact θ0
  have r0 : r 0 = T₀ := by
    refine hB ⟨hT₀.1.trans (rm I0).1, (rm I0).2⟩ ⟨hT₀.1, hT₀.2.le⟩ ?_
    rw [hr 0 I0, hk T₀ T0I, k0, C0, γ0]
  -- the two lifts
  set x : ℝ → ℂ := fun s => value (C.run (k (r s))) with hx
  have agree : EqOn γ x (Icc 0 (t₁:ℝ)) := by
    refine N79_1Dls.lifts_agree g hc t1pos γc (vC.comp (kc.comp rc rm) fun s hs => kI (rm hs)) γm
      (fun s hs => Ico_subset_Icc_self (N79_1Dls.strip_run g.markJ Ct (kI (rm hs))).2) (fun s hs => ?_) fun s u s0 su u1 => ?_
    · have h1 := hr s hs
      rw [hk _ (rm hs)] at h1
      exact (OnePoint.coe_injective h1).symm
    · obtain ⟨v, hv, vH⟩ := N4_6LiftDense.exists_interior_between ag aW a0 (s := s.toNNReal) (r := u.toNNReal)
        ((Real.toNNReal_lt_toNNReal_iff (s0.trans_lt su)).2 su) (by rw [aT]; exact ENNReal.coe_lt_top)
      have v1 : s ≤ v := (Real.toNNReal_le_iff_le_coe).1 hv.1.le
      have v2 : (v:ℝ) ≤ u := by
        have := NNReal.coe_le_coe.2 hv.2.le
        rwa [Real.coe_toNNReal _ (s0.trans su.le)] at this
      have vI : (v:ℝ) ∈ Icc (0:ℝ) t₁ := ⟨s0.trans v1, v2.trans u1⟩
      refine ⟨v, ⟨v1, v2⟩, fun n w hw e => ?_⟩
      rw [Φv _ vI, Real.toNNReal_coe] at e
      have h1 := inb v (NNReal.coe_le_coe.1 vI.2)
      exact off _ ⟨vH, h1.2⟩ ⟨w, hw, n, e⟩
  -- the image of a beginning
  have tI : (t:ℝ) ∈ Icc (0:ℝ) t₁ := ⟨t.2, htt⟩
  have sub : Icc (0:ℝ) t ⊆ Icc (0:ℝ) t₁ := Icc_subset_Icc_right tI.2
  obtain ⟨β, hβ, im⟩ : ∃ β ∈ Icc T₀ 1, r '' Icc 0 (t:ℝ) = Icc T₀ β := by
    have h1 := (rc.mono sub).image_Icc (show (0:ℝ) ≤ t from t.2)
    set lo := sInf (r '' Icc 0 (t:ℝ)) with hlo
    set hi := sSup (r '' Icc 0 (t:ℝ)) with hhi
    have h2 : T₀ ∈ Icc lo hi := h1 ▸ ⟨0, ⟨le_rfl, t.2⟩, r0⟩
    have h3 : lo ∈ r '' Icc 0 (t:ℝ) := h1.symm ▸ left_mem_Icc.2 (h2.1.trans h2.2)
    have h4 : hi ∈ r '' Icc 0 (t:ℝ) := h1.symm ▸ right_mem_Icc.2 (h2.1.trans h2.2)
    obtain ⟨s3, hs3, e3⟩ := h3
    obtain ⟨s4, hs4, e4⟩ := h4
    refine ⟨hi, e4 ▸ rm (sub hs4), ?_⟩
    rw [h1, le_antisymm h2.1 (e3 ▸ (rm (sub hs3)).1)]
  have βI : Icc T₀ β ⊆ Icc T₀ 1 := Icc_subset_Icc_right hβ.2
  have kim : k '' Icc T₀ β = Icc 0 (k β) := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨(kI (βI hs)).1, km.monotoneOn (βI hs) hβ hs.2⟩
    · have := intermediate_value_Icc hβ.1 (kc.mono βI)
      rwa [k0] at this
  have eq1 : C.run '' Icc 0 (k β) = (fun z => pt (θ z)) '' a.track t := by
    rw [← kim, ← im, image_image, image_image]
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨a.η s.toNNReal, ⟨s.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hs.2⟩, rfl⟩, ?_⟩
      show pt (γ s) = C.run (k (r s))
      rw [agree (sub hs)]
      exact ((N79_1Dls.strip_run g.markJ Ct (kI (rm (sub hs)))).1).symm
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hs' : (s:ℝ) ∈ Icc (0:ℝ) t := ⟨s.2, hs.2⟩
      refine ⟨s, hs', ?_⟩
      show C.run (k (r s)) = pt (θ (a.η s))
      rw [(N79_1Dls.strip_run g.markJ Ct (kI (rm (sub hs')))).1]
      have h1 := agree (sub hs')
      simp only [hγ, Real.toNNReal_coe] at h1
      rw [h1]
  refine ⟨k β, ⟨lt_of_le_of_ne (kI hβ).1 fun h => ?_, (kI hβ).2⟩, eq1⟩
  -- a point inside
  obtain ⟨v, hv, vH⟩ := N4_6LiftDense.exists_interior_between ag aW a0 ht (by rw [aT]; exact ENNReal.coe_lt_top)
  have h1 : pt (θ (a.η v)) ∈ C.run '' Icc 0 (k β) := eq1 ▸ ⟨a.η v, ⟨v, ⟨zero_le, hv.2.le⟩, rfl⟩, rfl⟩
  obtain ⟨w, hw, e⟩ := h1
  rw [← h] at hw
  have w0 : w = 0 := le_antisymm hw.2 hw.1
  have e' : θ (a.η v) = J.force * Complex.I := by
    rw [← C0, ← w0, e]; rfl
  have h2 := (θm ⟨vH, (inb v (hv.2.le.trans htt)).2⟩).1
  rw [e'] at h2
  simp at h2

end IGBlueprint.Lib.N79_1Dlp
