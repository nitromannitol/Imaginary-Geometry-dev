import IGBlueprint.Lib.N11_4RnoDefs
import IGBlueprint.Lib.N11_1FinCycB

/-! # Node 11.4, `NearOrd`: a side of the path goes to the same side

`O` is a common part of two domains, `Y ∘ M` and `Y' ∘ M'` its two charts, `Rim` holds for both. Boundary points on the path go to
boundary points on the path in the order of the time (`Tie`), and one free point `(xq, yq)` is known in both charts. Then the cyclic order of three
accesses (`N11_1FinCyc.cyc`) and the direction of the time say that left goes to left and right to right (`Tie.left`, `Tie.right`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_4Rno

open IGBlueprint
open IGBlueprint.Lib.N11_1FinGeo (value_pt pt_inj pt_open)
open IGBlueprint.Lib.N11_1FinDefs (Fine)
open IGBlueprint.Lib.N11_1FinCur (cutE)
open IGBlueprint.Lib.N11_1FinCyc

/-! ### A function with finitely many limit points converges -/

theorem lim_of_finite {x r : ℝ} (hr : 0 < r) {ψ : ℂ → ℂ} (hc : ContinuousOn ψ (ball (x : ℂ) r ∩ H)) {F : Set Sph} (hF : F.Finite)
    (h : ∀ 𝒱 : Ultrafilter ℂ, (𝒱 : Filter ℂ) ≤ 𝓝[H] (x : ℂ) → ∀ y : Sph, Tendsto (fun ζ => pt (ψ ζ)) 𝒱 (𝓝 y) → y ∈ F) :
    ∃ y ∈ F, Tendsto (fun ζ => pt (ψ ζ)) (𝓝[H] (x : ℂ)) (𝓝 y) := by
  have hcv : ∀ 𝒱 : Ultrafilter ℂ, ∃ y : Sph, Tendsto (fun ζ => pt (ψ ζ)) (𝒱 : Filter ℂ) (𝓝 y) := fun 𝒱 => by
    obtain ⟨y, -, hy⟩ := (isCompact_univ (X := Sph)).ultrafilter_le_nhds (𝒱.map fun ζ => pt (ψ ζ)) (by simp)
    exact ⟨y, hy⟩
  obtain ⟨U, hU, hd⟩ := hF.t2_separation
  have h1 : ∀ᶠ ζ in 𝓝[H] (x : ℂ), ∃ y ∈ F, pt (ψ ζ) ∈ U y := by
    by_contra hn
    have : (𝓝[H] (x : ℂ) ⊓ 𝓟 {ζ | ¬ ∃ y ∈ F, pt (ψ ζ) ∈ U y}).NeBot := frequently_iff_neBot.1 (not_eventually.1 hn)
    obtain ⟨𝒱, h𝒱⟩ := Ultrafilter.exists_le (𝓝[H] (x : ℂ) ⊓ 𝓟 {ζ | ¬ ∃ y ∈ F, pt (ψ ζ) ∈ U y})
    obtain ⟨y, hy⟩ := hcv 𝒱
    have hyF := h 𝒱 (h𝒱.trans inf_le_left) y hy
    have h2 : ∀ᶠ ζ in (𝒱 : Filter ℂ), pt (ψ ζ) ∈ U y := hy.eventually ((hU y).2.mem_nhds (hU y).1)
    have h3 : ∀ᶠ ζ in (𝒱 : Filter ℂ), ¬ ∃ y ∈ F, pt (ψ ζ) ∈ U y := (h𝒱.trans inf_le_right) (mem_principal_self _)
    obtain ⟨ζ, h4, h5⟩ := (h2.and h3).exists
    exact h5 ⟨y, hyF, h4⟩
  obtain ⟨r', hr', hb⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set r₁ := min r r' with hr₁
  have hr₁0 : 0 < r₁ := lt_min hr hr'
  set B := ball (x : ℂ) r₁ ∩ H with hB
  have hBn : B ∈ 𝓝[H] (x : ℂ) := inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr₁0)) self_mem_nhdsWithin
  have hne : (𝓝[H] (x : ℂ)).NeBot := N4_5X.nhdsWithin_QH_neBot x
  have hpre : IsPreconnected ((fun ζ => pt (ψ ζ)) '' B) :=
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (pt_open.continuous.comp_continuousOn (hc.mono (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _)))))
  have hsub : ∀ ζ ∈ B, ∃ y ∈ F, pt (ψ ζ) ∈ U y := fun ζ hζ => hb ⟨ball_subset_ball (min_le_right _ _) hζ.1, hζ.2⟩
  obtain ⟨ζ₀, hζ₀⟩ := hne.nonempty_of_mem hBn
  obtain ⟨y₀, hy₀, h0⟩ := hsub ζ₀ hζ₀
  have hall : (fun ζ => pt (ψ ζ)) '' B ⊆ U y₀ := by
    refine hpre.subset_left_of_subset_union (hU y₀).2 (v := ⋃ y ∈ F \ {y₀}, U y) (isOpen_biUnion fun y _ => (hU y).2) ?_ ?_
      ⟨_, mem_image_of_mem _ hζ₀, h0⟩
    · refine disjoint_iUnion₂_right.2 fun y hy => ?_
      exact hd hy₀ hy.1 fun e => hy.2 e.symm
    · rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨y, hy, h2⟩ := hsub ζ hζ
      by_cases e : y = y₀
      · exact Or.inl (e ▸ h2)
      · exact Or.inr (mem_biUnion ⟨hy, e⟩ h2)
  refine ⟨y₀, hy₀, (tendsto_iff_ultrafilter _ _ _).2 fun 𝒱 h𝒱 => ?_⟩
  obtain ⟨y, hy⟩ := hcv 𝒱
  have hyF := h 𝒱 h𝒱 y hy
  by_cases e : y = y₀
  · exact e ▸ hy
  · have h2 : ∀ᶠ ζ in (𝒱 : Filter ℂ), pt (ψ ζ) ∈ U y := hy.eventually ((hU y).2.mem_nhds (hU y).1)
    have h3 : ∀ᶠ ζ in (𝒱 : Filter ℂ), pt (ψ ζ) ∈ U y₀ := by
      filter_upwards [h𝒱 hBn] with ζ hζ using hall (mem_image_of_mem _ hζ)
    obtain ⟨ζ, h4, h5⟩ := (h2.and h3).exists
    exact absurd h5 (disjoint_left.1 (hd hyF hy₀ e) h4)

/-! ### One chart -/

variable {k cL cR : ℝ} {w : Word} {a : Stage} {T : ℝ≥0∞} {S : Set ℂ} {m : ℂ → ℝ} {Y : ℂ → ℂ} {b l : ℂ → ℝ} {Bad : Finset ℝ}
  {h : ℝ → ℝ} {G : ℝ → Sph} {θ : ℝ → ℝ≥0} {L R : Set ℝ}

theorem realPt_im {v : ℝ} {g : ℂ} (e : realPt v = pt g) : g.im = 0 := by
  have : (v : ℂ) = g := pt_inj (show pt _ = pt _ from e)
  rw [← this]; simp

/-- A boundary point in the open half-plane is on the path. -/
theorem Rim.on_path (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R) {y : ℝ} (hy : y ∉ Bad) {g : ℂ} (hg : 0 < g.im) (e : G y = pt g) :
    y ∈ L ∪ R := by
  by_contra hn
  obtain ⟨v, h1, -⟩ := hR.free y hy (fun h => hn (Or.inl h)) fun h => hn (Or.inr h)
  exact hg.ne' (realPt_im (h1.symm.trans e))

/-- The time of a boundary point on the path. -/
theorem Rim.time (hF : Fine w a) (hT : T ≤ a.life) (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R) {y : ℝ} (hy : y ∉ Bad) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ T) (hi : 0 < (a.η s).im) (e : G y = pt (a.η s)) : y ∈ L ∪ R ∧ θ y = s := by
  have h1 := hR.on_path hy hi e
  obtain ⟨-, h3, h4, h5⟩ := hR.strand y hy h1
  have h6 : a.η (θ y) = a.η s := pt_inj (h4.symm.trans e)
  refine ⟨h1, ?_⟩
  rcases eq_or_lt_of_le hs with h7 | h7
  · exact absurd (by rw [h6, ← h7, ENNReal.toNNReal_coe]) (h5 (h7 ▸ ENNReal.coe_ne_top))
  · exact hF.simple.1 (show ((θ y : ℝ≥0) : ℝ≥0∞) < a.life from h3.trans_le hT) (show (s : ℝ≥0∞) < a.life from h7.trans_le hT) h6

/-- A point in the open half-plane is met finitely often. -/
theorem Rim.finite (hF : Fine w a) (hT : T ≤ a.life) (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R) {s : ℝ≥0} (hs : (s : ℝ≥0∞) ≤ T)
    (hi : 0 < (a.η s).im) : {y : ℝ | G y = pt (a.η s)}.Finite := by
  have hL : ({y | G y = pt (a.η s)} ∩ {y | y ∉ Bad ∧ y ∈ L}).Subsingleton := fun x hx y hy => by
    by_contra hne
    have e1 := (hR.time hF hT hx.2.1 hs hi hx.1).2
    have e2 := (hR.time hF hT hy.2.1 hs hi hy.1).2
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (hR.incL x hx.2.1 y hy.2.1 hx.2.2 hy.2.2 h1).ne (e1.trans e2.symm)
    · exact (hR.incL y hy.2.1 x hx.2.1 hy.2.2 hx.2.2 h1).ne (e2.trans e1.symm)
  have hRt : ({y | G y = pt (a.η s)} ∩ {y | y ∉ Bad ∧ y ∈ R}).Subsingleton := fun x hx y hy => by
    by_contra hne
    have e1 := (hR.time hF hT hx.2.1 hs hi hx.1).2
    have e2 := (hR.time hF hT hy.2.1 hs hi hy.1).2
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (hR.decR x hx.2.1 y hy.2.1 hx.2.2 hy.2.2 h1).ne (e2.trans e1.symm)
    · exact (hR.decR y hy.2.1 x hx.2.1 hy.2.2 hx.2.2 h1).ne (e1.trans e2.symm)
  refine ((Bad.finite_toSet.union hL.finite).union hRt.finite).subset fun y hy => ?_
  by_cases hB : y ∈ Bad
  · exact Or.inl (Or.inl hB)
  · rcases (hR.time hF hT hB hs hi hy).1 with h1 | h1
    · exact Or.inl (Or.inr ⟨hy, hB, h1⟩)
    · exact Or.inr ⟨hy, hB, h1⟩

/-- Every point is met finitely often. -/
theorem Rim.fin (hF : Fine w a) (hT : T ≤ a.life) (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R) (g : Sph) : {y : ℝ | G y = g}.Finite := by
  have hth : ∀ x ∉ Bad, x ∈ L ∪ R → G x = g → ∀ y ∉ Bad, y ∈ L ∪ R → G y = g → θ x = θ y := fun x a1 a2 a3 y b1 b2 b3 => by
    obtain ⟨-, c1, c2, -⟩ := hR.strand x a1 a2
    obtain ⟨-, d1, d2, -⟩ := hR.strand y b1 b2
    exact hF.simple.1 (show _ < a.life from c1.trans_le hT) (show _ < a.life from d1.trans_le hT)
      (pt_inj ((c2.symm.trans a3).trans (d2.symm.trans b3).symm))
  have hL : ({y | G y = g} ∩ {y | y ∉ Bad ∧ y ∈ L}).Subsingleton := fun x hx y hy => by
    by_contra hne
    have e1 := hth x hx.2.1 (Or.inl hx.2.2) hx.1 y hy.2.1 (Or.inl hy.2.2) hy.1
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (hR.incL x hx.2.1 y hy.2.1 hx.2.2 hy.2.2 h1).ne e1
    · exact (hR.incL y hy.2.1 x hx.2.1 hy.2.2 hx.2.2 h1).ne' e1
  have hRt : ({y | G y = g} ∩ {y | y ∉ Bad ∧ y ∈ R}).Subsingleton := fun x hx y hy => by
    by_contra hne
    have e1 := hth x hx.2.1 (Or.inr hx.2.2) hx.1 y hy.2.1 (Or.inr hy.2.2) hy.1
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact (hR.decR x hx.2.1 y hy.2.1 hx.2.2 hy.2.2 h1).ne' e1
    · exact (hR.decR y hy.2.1 x hx.2.1 hy.2.2 hx.2.2 h1).ne e1
  have hfr : ({y | G y = g} ∩ {y | y ∉ Bad ∧ y ∉ L ∪ R}).Subsingleton := fun x hx y hy => by
    by_contra hne
    obtain ⟨u, a1, -⟩ := hR.free x hx.2.1 (fun h => hx.2.2 (Or.inl h)) fun h => hx.2.2 (Or.inr h)
    have a2 : G y = realPt u := (show G y = g from hy.1).trans ((show G x = g from hx.1).symm.trans a1)
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact lt_irrefl _ (hR.mono x hx.2.1 y hy.2.1 hx.2.2 hy.2.2 u u a1 a2 h1)
    · exact lt_irrefl _ (hR.mono y hy.2.1 x hx.2.1 hy.2.2 hx.2.2 u u a2 a1 h1)
  refine (((Bad.finite_toSet.union hL.finite).union hRt.finite).union hfr.finite).subset fun y hy => ?_
  by_cases hB : y ∈ Bad
  · exact Or.inl (Or.inl (Or.inl hB))
  by_cases h1 : y ∈ L
  · exact Or.inl (Or.inl (Or.inr ⟨hy, hB, h1⟩))
  by_cases h2 : y ∈ R
  · exact Or.inl (Or.inr ⟨hy, hB, h2⟩)
  · exact Or.inr ⟨hy, hB, fun h => h.elim h1 h2⟩

theorem inv_Y (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R) {z : ℂ} (hz : z ∈ S) : invFunOn Y S (Y z) = z := by
  have h1 : ∃ z' ∈ S, Y z' = Y z := ⟨z, hz, rfl⟩
  exact hR.side.bij.injOn (invFunOn_mem h1) hz (invFunOn_eq h1)

/-- **The limits in the chart** of points which tend to a point of the path in the open half-plane. -/
theorem Rim.cluster (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R) (hSo : IsOpen S) {g : ℂ} (hg : g ∉ S) {ι : Type*} (𝒱 : Ultrafilter ι)
    {φ : ι → ℂ} (hφ : ∀ᶠ i in (𝒱 : Filter ι), φ i ∈ S) (hl : Tendsto φ 𝒱 (𝓝 g)) {y : Sph} (hy : Tendsto (fun i => pt (Y (φ i))) 𝒱 (𝓝 y)) :
    y = pole ∨ ∃ y₀ : ℝ, y = realPt y₀ ∧ G y₀ = pt g := by
  rcases eq_or_ne y pole with h0 | h0
  · exact Or.inl h0
  right
  obtain ⟨v, rfl⟩ : ∃ v : ℂ, pt v = y := ⟨value y, N11_1FinGeo.pt_value h0⟩
  have h1 : Tendsto (fun i => Y (φ i)) 𝒱 (𝓝 v) := (N4_5.continuousAt_value h0).tendsto.comp hy
  have hH : ∀ᶠ i in (𝒱 : Filter ι), Y (φ i) ∈ H := by filter_upwards [hφ] with i hi using hR.side.bij.mapsTo hi
  have hv : 0 ≤ v.im := ge_of_tendsto ((Complex.continuous_im.tendsto v).comp h1)
    (by filter_upwards [hH] with i hi using le_of_lt (show 0 < (Y (φ i)).im from hi))
  rcases eq_or_lt_of_le hv with h2 | h2
  · have e : v = ((v.re : ℝ) : ℂ) := Complex.ext rfl (by simpa using h2.symm)
    refine ⟨v.re, by rw [e]; simp [realPt], ?_⟩
    have h3 := (hR.land v.re).comp (tendsto_nhdsWithin_iff.2 ⟨e ▸ h1, hH⟩)
    refine tendsto_nhds_unique h3 (Tendsto.congr' ?_ (pt_open.continuous.continuousAt.tendsto.comp hl))
    filter_upwards [hφ] with i hi
    show pt (φ i) = pt (invFunOn Y S (Y (φ i)))
    rw [inv_Y hR hi]
  · exfalso
    have hinv := N11_1FinGeo.inv_diff hSo hR.side.diff hR.side.bij.injOn
    rw [hR.side.bij.image_eq] at hinv
    have h3 : ContinuousAt (invFunOn Y S) v := (hinv.differentiableAt (QuantumZipper.isOpen_H.mem_nhds h2)).continuousAt
    have h4 : g = invFunOn Y S v := tendsto_nhds_unique hl ((h3.tendsto.comp h1).congr' (by
      filter_upwards [hφ] with i hi using inv_Y hR hi))
    exact hg (h4 ▸ invFunOn_mem (hR.side.bij.surjOn h2))

/-- Two points of the path do not belong to the same point of the chart. -/
theorem Rim.sep_lim (hR : Rim k cL cR w a T S m Y b l Bad h G θ L R) {F F' : Filter ℂ} [F.NeBot] [F'.NeBot] {φ φ' : ℂ → ℂ}
    (hφ : ∀ᶠ i in F, φ i ∈ S) (hφ' : ∀ᶠ i in F', φ' i ∈ S) {g g' : ℂ} (hl : Tendsto φ F (𝓝 g)) (hl' : Tendsto φ' F' (𝓝 g')) {y : Sph}
    (hyc : y = pole ∨ (∃ y₀ : ℝ, y = realPt y₀ ∧ G y₀ = pt g) ∧ ∃ y₀ : ℝ, y = realPt y₀ ∧ G y₀ = pt g')
    (hy : Tendsto (fun i => pt (Y (φ i))) F (𝓝 y)) (hy' : Tendsto (fun i => pt (Y (φ' i))) F' (𝓝 y)) : g = g' := by
  rcases hyc with rfl | ⟨⟨y₀, e1, e2⟩, y₁, e3, e4⟩
  · obtain ⟨g₀, h0⟩ := hR.top
    have key : ∀ {F : Filter ℂ} [F.NeBot] {φ : ℂ → ℂ} {g : ℂ}, (∀ᶠ i in F, φ i ∈ S) → Tendsto φ F (𝓝 g) →
        Tendsto (fun i => pt (Y (φ i))) F (𝓝 pole) → pt g = g₀ := fun {F} _ {φ g} h1 h2 h3 => by
      have h4 : Tendsto (fun i => Y (φ i)) F (cocompact ℂ ⊓ 𝓟 H) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (by filter_upwards [h1] with i hi using hR.side.bij.mapsTo hi)⟩
        rw [← coclosedCompact_eq_cocompact]
        rw [← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap_iff.2 h3
      refine tendsto_nhds_unique (pt_open.continuous.continuousAt.tendsto.comp h2) ((h0.comp h4).congr' ?_)
      filter_upwards [h1] with i hi
      show pt (invFunOn Y S (Y (φ i))) = pt (φ i)
      rw [inv_Y hR hi]
    exact pt_inj ((key hφ hl hy).trans (key hφ' hl' hy').symm)
  · have : y₀ = y₁ := by
      have := pt_inj (show pt _ = pt _ from e1.symm.trans e3); exact_mod_cast this
    subst this
    exact pt_inj (e2.symm.trans e4)

end IGBlueprint.Lib.N11_4Rno
