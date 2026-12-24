import IGBlueprint.Lib.N78_MxwStp
import IGBlueprint.Lib.N78_MypTop

/-!
# Node 78.1, `SameStep`: the picture

`pic_of`: the hypotheses of `SameStep` on the three lines, the head and the two charts give a picture `Pic` with `D` and `V` the images of the half plane.
The point is `join`: a point of the edge on the boundary of the chart at the tip is joined to infinity inside the edge. If the first line ends at infinity, the middle
curve may be an island; but an island is not on the boundary of the component at the tip, since the boundary is connected.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myp

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N78_Mxf IGBlueprint.Lib.N78_Mxw

/-- Joined to infinity inside `E`. -/
def Out (E : Set Sph) (p : Sph) : Prop := ∃ N ⊆ E, IsPreconnected N ∧ p ∈ N ∧ pole ∈ N

theorem Out.step {E S : Set Sph} {p r : Sph} (h : Out E r) (hS : IsPreconnected S) (hSE : S ⊆ E) (hr : r ∈ S) (hp : p ∈ S) : Out E p := by
  obtain ⟨N, h1, h2, h3, h4⟩ := h
  exact ⟨S ∪ N, union_subset hSE h1, hS.union r hr h3 h2, Or.inl hp, Or.inr h4⟩

theorem trace_pre (c : Curve) : IsPreconnected c.trace := isPreconnected_Icc.image _ (N17_2Window.continuous_run c).continuousOn

theorem real_pole {s : ℝ} (hs : s ≠ 0) (t : ℝ) : Tendsto (fun n : ℕ => realPt (t + s * n)) atTop (𝓝 pole) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun n : ℕ => |s| * (n : ℝ) - |t|) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (abs_pos.2 hs))
  refine tendsto_atTop_mono (fun n => ?_) h1
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h2 := abs_sub_abs_le_abs_sub (s * n) (-t)
  rw [abs_mul, abs_neg, Nat.abs_cast, sub_neg_eq_add, add_comm (s * (n : ℝ)) t] at h2
  exact h2

/-- A real point of the edge which is not 0. -/
theorem out_real {E : Set Sph} (hE : IsClosed E) (ho : ∀ t t' : ℝ, realPt t ∈ E → (0 < t ∧ t ≤ t' ∨ t' ≤ t ∧ t < 0) → realPt t' ∈ E) {t : ℝ} (ht : t ≠ 0)
    (h : realPt t ∈ E) : Out E (realPt t) := by
  have hc : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  rcases lt_or_gt_of_ne ht with h0 | h0
  · refine ⟨closure (realPt '' Iic t), hE.closure_subset_iff.2 ?_, (isPreconnected_Iic.image _ hc.continuousOn).closure, subset_closure ⟨t, mem_Iic.2 le_rfl, rfl⟩,
      mem_closure_of_tendsto (real_pole (s := -1) (by norm_num) t) (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)⟩
    · rintro _ ⟨t', ht', rfl⟩; exact ho t t' h (Or.inr ⟨ht', h0⟩)
    · show t + -1 * (n : ℝ) ≤ t; linarith [n.cast_nonneg (α := ℝ)]
  · refine ⟨closure (realPt '' Ici t), hE.closure_subset_iff.2 ?_, (isPreconnected_Ici.image _ hc.continuousOn).closure, subset_closure ⟨t, mem_Ici.2 le_rfl, rfl⟩,
      mem_closure_of_tendsto (real_pole (s := 1) one_ne_zero t) (Eventually.of_forall fun n => ⟨_, ?_, rfl⟩)⟩
    · rintro _ ⟨t', ht', rfl⟩; exact ho t t' h (Or.inl ⟨h0, ht'⟩)
    · show t ≤ t + 1 * (n : ℝ); linarith [n.cast_nonneg (α := ℝ)]

theorem comp_img {S : Set ℂ} {A : Set Sph} (h : pt '' S = A) {z₀ : ℂ} (hz : z₀ ∈ S) : IsComp A (pt '' connectedComponentIn S z₀) :=
  ⟨pt z₀, h ▸ ⟨z₀, hz, rfl⟩, by rw [HydroTrack.pt_image_connectedComponentIn, h]⟩

theorem off_img {S : Set ℂ} {T : Set Sph} (h : ∀ z ∈ H, z ∈ S ↔ pt z ∈ T) : pt '' (H \ S) = half \ T := by
  ext p
  constructor
  · rintro ⟨z, ⟨hz, hS⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, fun hT => hS ((h z hz).2 hT)⟩
  · rintro ⟨⟨z, hz, rfl⟩, hT⟩; exact ⟨z, ⟨hz, fun hS => hT ((h z hz).1 hS)⟩, rfl⟩

theorem pic_of {w w₁ : Word} {y : Curve} {zm zh : ℂ} {k : Three} {E : Set Sph} {f₁ f : SphereMap} {a₁ : ℂ → ℝ} (lh : LineOK zh k.2.2) (hE : IsClosed E)
    (hgo : GoesOn zm k) (hok : EdgeOK zm zh k E) (hyE : Disjoint y.trace E) (hh : HeadOK w y f₁ a₁ w₁) (hf0 : f (pt 0) = y.finish) (hfp : f pole ∈ E)
    (hcomp : ∃ z₀ ∈ H \ recSet zm zh (k, y), Extended f half (pt '' connectedComponentIn (H \ recSet zm zh (k, y)) z₀)) :
    ∃ D V, Pic y E D V f₁ f ∧ V ⊆ pt '' (H \ recSet zm zh (k, y)) := by
  obtain ⟨hys, hy0, hyc, -, -, hf₁0, hf₁p, ⟨z₁, hz₁, he₁⟩, -⟩ := hh
  obtain ⟨z₀, hz₀, he⟩ := hcomp
  obtain ⟨hTE, hET, hor⟩ := hok
  set L := (Ray.limitPath hWin zm k.1) with hL
  set Lh := (Ray.limitPath hWin zh k.2.2) with hLh
  have i1 : L.trace ⊆ E := fun p hp => hTE (Or.inl (Or.inl hp))
  have i2 : k.2.1.trace ⊆ E := fun p hp => hTE (Or.inl (Or.inr hp))
  have i3 : Lh.trace ⊆ E := fun p hp => hTE (Or.inr hp)
  have e₁ : pt '' (H \ y.finiteTrace) = half \ y.trace := off_img fun z _ => Iff.rfl
  have e₂ : pt '' (H \ recSet zm zh (k, y)) = half \ (E ∪ y.trace) := off_img fun z hz => by
    constructor
    · rintro (h | h)
      · exact Or.inl (hTE h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (hET ⟨h, ⟨z, hz, rfl⟩⟩)
      · exact Or.inr h
  have hVC := comp_img e₂ hz₀
  have hfin : ∀ c : Curve, c.finish ∈ c.trace := fun c => ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hsta : ∀ c : Curve, c.start ∈ c.trace := fun c => ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hpE : pole ∈ E := by
    rcases hgo with h | ⟨-, -, h⟩
    · exact i1 (h ▸ hfin _)
    · exact i2 (h ▸ hfin _)
  have hP : Out E pole := ⟨{pole}, singleton_subset_iff.2 hpE, isPreconnected_singleton, rfl, rfl⟩
  have h0E : ∀ t : ℝ, realPt t ∈ E → t ≠ 0 := fun t ht h => by
    rw [h, ← zero_eq, ← hy0] at ht; exact disjoint_left.1 hyE (hsta y) ht
  have hR : ∀ t : ℝ, realPt t ∈ E → Out E (realPt t) := fun t ht => out_real hE hor (h0E t ht) ht
  have hcE : ∀ p ∈ closure half, p ∉ half → p ∈ E → Out E p := fun p hp hn hpE' => by
    rcases cl_cases hp with h | rfl | ⟨t, rfl⟩
    exacts [absurd h hn, hP, hR t hpE']
  have oL : ∀ p ∈ L.trace, Out E p := fun p hp => by
    rcases hgo with h | ⟨-, h1, h2⟩
    · exact hP.step (trace_pre _) i1 (h ▸ hfin _) hp
    · exact (hP.step (p := k.2.1.start) (trace_pre _) i2 (h2 ▸ hfin _) (hsta _)).step (trace_pre _) i1 (h1 ▸ hfin _) hp
  have oH : ∀ p ∈ Lh.trace, Out E p := fun p hp =>
    (hcE Lh.finish (lh.1 (hfin _)) lh.2 (i3 (hfin _))).step (trace_pre _) i3 (hfin _) hp
  refine ⟨_, _, ⟨hys, hy0, hyc, hE, hyE, comp_img e₁ hz₁, hVC, he₁, he, hf₁0, hf0, hf₁p, hfp, hpE, hor, fun u hu hn huE => ?_⟩, ?_⟩
  swap
  · rw [e₂]; exact comp_sub hVC
  have hVh : pt '' connectedComponentIn (H \ recSet zm zh (k, y)) z₀ ⊆ half := (comp_sub hVC).trans sdiff_subset
  have hcl : ∀ u ∈ closure half, f u ∈ closure half := fun u hu => closure_mono hVh (img_cl he hu)
  show Out E (f u)
  by_cases hfu : f u ∈ half
  swap
  · exact hcE _ (hcl u hu) hfu huE
  rcases hET ⟨huE, hfu⟩ with (h | h) | h
  · exact oL _ h
  swap
  · exact oH _ h
  -- the middle curve
  by_contra hno
  have hC : ∀ p ∈ k.2.1.trace, ¬ Out E p := fun p hp ho => hno (ho.step (trace_pre _) i2 hp h)
  have cl : ∀ c : Curve, IsClosed c.trace := fun c => (N19_2.isCompact_trace c).isClosed
  have hhc : IsClosed (halfᶜ : Set Sph) := N17_2Far.isOpen_half.isClosed_compl
  set K : Set Sph := L.trace ∪ Lh.trace ∪ y.trace ∪ halfᶜ with hK
  have hKc : IsClosed K := (((cl _).union (cl _)).union (cl _)).union hhc
  have hsub : f '' (closure half \ half) ⊆ k.2.1.trace ∪ K := by
    rintro _ ⟨p, ⟨hp, hpn⟩, rfl⟩
    by_cases h1 : f p ∈ half
    · by_cases h2 : f p ∈ E
      · rcases hET ⟨h2, h1⟩ with (h3 | h3) | h3
        · exact Or.inr (Or.inl (Or.inl (Or.inl h3)))
        · exact Or.inl h3
        · exact Or.inr (Or.inl (Or.inl (Or.inr h3)))
      · by_cases h3 : f p ∈ y.trace
        · exact Or.inr (Or.inl (Or.inr h3))
        · exact absurd ⟨h1, fun h => h.elim h2 h3⟩ (bdry sdiff_subset hVC he hp hpn)
    · exact Or.inr (Or.inr h1)
  have hpre : IsPreconnected (f '' (closure half \ half)) := by
    refine IsPreconnected.image ?_ _ (he.2.mono sdiff_subset)
    rw [← N7_4.frontier_half_eq]; exact N17_2Far.isPreconnected_frontier_half
  obtain ⟨_, ⟨p, ⟨hp, hpn⟩, rfl⟩, hp1, hp2⟩ := isPreconnected_closed_iff.1 hpre _ K (cl k.2.1) hKc hsub ⟨_, ⟨u, ⟨hu, hn⟩, rfl⟩, h⟩
    ⟨_, ⟨pt 0, ⟨by rw [zero_eq]; exact real_cl 0, by rw [zero_eq]; exact real_off 0⟩, rfl⟩, Or.inl (Or.inr (by rw [hf0]; exact hfin y))⟩
  rcases hp2 with ((h1 | h1) | h1) | h1
  · exact hC _ hp1 (oL _ h1)
  · exact hC _ hp1 (oH _ h1)
  · exact disjoint_left.1 hyE h1 (i2 hp1)
  · exact hC _ hp1 (hcE _ (hcl p hp) h1 (i2 hp1))

end IGBlueprint.Lib.N78_Myp
