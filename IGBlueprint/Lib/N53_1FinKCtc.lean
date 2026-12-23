import IGBlueprint.Lib.N53_1FinKVis

/-!
# Node 53.1, `HostStep`: the data `Vis` at the contacts of the path of a mark
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc IsPath sameOut_iff sameIn_iff)
open IGBlueprint.Lib.N28_4Fin (Ridge Mat mat_of_rule)
open IGBlueprint.Lib.N32_1Fin (World pth)
open IGBlueprint.Lib.N36_2Fin (ang)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_3Fin (Nwl Meet)

variable {k : ℝ} {E E' : ℂ → PlaneRay} {δ : ℤ} {A P : Passage} {s₀ s₁ t₀ t₁ : ℝ} {l : Lens} {q : ℕ → ℂ} {i m : ℕ}

theorem ang_diff (e s : Side) : ∃ n : ℤ, -(ang s * chi k) - -(ang e * chi k) = n * (π * chi k) := by
  cases e <;> cases s
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp only [ang, Side.select]; push_cast; ring⟩
  · exact ⟨-1, by simp only [ang, Side.select]; push_cast; ring⟩
  · exact ⟨0, by simp⟩

namespace Pln
variable (G : Pln k E E' (range q) δ A P s₀ s₁ t₀ t₁ l (q i) (q m))
include G

/-- **The data at a contact.** -/
theorem vis_at {s : Side} {b : ℝ → ℂ} (hb : G.Lft s b) {M : Set ℂ} {T T₁ tT : ℝ} {ζ : ℝ → ℂ} (Z : G.Zet s b M T T₁ ζ) (hT : Mat (G.ray s) (G.wall s) T tT)
    (hl : ∀ s' t', Mat (G.ray s) (G.wall s) s' t' → T ≤ s' ∧ tT ≤ t')
    {S₀ : Set Sample} {h : HField} {g : PlaneField} {R : Side → ℂ → Passage} {B : ℂ → ℝ} (D : Cdt k S₀ E E' (range q) l (q i) h g R B)
    {β : ℝ → ℂ} {c t u₀ u₁ : ℝ} (h0 : u₀ < t) (h1 : t < u₁) (hβ : ∀ r ∈ Icc u₀ u₁, β r = ζ (r + c)) (hu : u₁ + c ≤ T₁) (ht : t + c ≤ T) (him : (β t).im = 0) :
    ∃ (y₀ : ℝ) (d : Receiver) (AA C : Passage) (s' t' : ℝ) (O : Window) (σ : ℝ → ℝ), ∃ v₀ ∈ Ico u₀ t,
      (t + c = T ∧ Vis k (ang s) S₀ h β t v₀ t y₀ g d AA C s' t' O σ ∧ Mrg AA C s' t') ∨
      (t + c < T ∧ ∃ v₁ ∈ Ioc t u₁, ∃ D', Vis k (ang s) S₀ h β t v₀ v₁ y₀ g d AA C s' t' O σ ∧ AA.signed C k s' t' d.s.opp D' ∧ 0 < d.s.opp.sign * D') := by
  have mt : t ∈ Icc u₀ u₁ := ⟨h0.le, h1.le⟩
  have hJ : ∀ {r}, r ≤ u₁ → r + c ≤ T₁ := fun h => by linarith
  -- the point of the line
  set y₀ := (β t).re with hy₀
  have e0 : β t = y₀ := Complex.ext (by simp [hy₀]) (by simp [him])
  have e0' : ζ (t + c) = y₀ := (hβ t mt).symm.trans e0
  have hy0 : y₀ ≠ 0 := fun h => Z.ne _ (hJ h1.le) (by rw [e0', h]; simp)
  obtain ⟨e, he⟩ : ∃ e : Side, 0 < e.sign * y₀ := by
    rcases hy0.lt_or_gt with h | h
    exacts [⟨.left, by simp only [Side.sign]; linarith⟩, ⟨.right, by simp only [Side.sign]; linarith⟩]
  have hzS : q i ∈ range q := mem_range_self i
  have huS : q m ∈ range q := mem_range_self m
  have Ra := D.ray e _ hzS
  have Rb := D.ray s _ huS
  have hsel : ∀ (e : Side) (v : ℂ), pth (e.select E E') v = e.select (pth E v) (pth E' v) := fun e v => by cases e <;> rfl
  have pa : (R e (q i)).pos = G.wall e := Ra.pos.trans (hsel _ _)
  have pb : (R s (q m)).pos = G.ray s := Rb.pos.trans (hsel _ _)
  set a := R e (q i) with ha
  set bb := R s (q m) with hbb
  obtain ⟨ρ, δ', hN⟩ := G.nwl he pa
  obtain ⟨η, hη, hloc⟩ := G.chart_near (y₀ := (y₀ : ℂ)) (sgn_cl y₀)
  -- the path near the contact
  have hsee : ∀ r ≤ T₁, l.chartAt (q i) (pt (ζ r)) = pt (bb.pos r) := fun r hr => by
    rw [G.at_cl (Z.cl r hr), Z.val r hr, hb.val, pb]
  have hζc : ContinuousOn (fun r => ζ (r + c)) (Icc u₀ u₁) := Z.cont.comp (by fun_prop) fun r hr => hJ hr.2
  obtain ⟨ε, hε, hnear⟩ := Metric.continuousWithinAt_iff.1 (hζc t mt) η hη
  set w₀ := max u₀ (t - ε / 2) with hw₀
  set w₁ := min u₁ (t + ε / 2) with hw₁
  have h0' : w₀ < t := max_lt h0 (by linarith)
  have h1' : t < w₁ := lt_min h1 (by linarith)
  have hsub : Icc w₀ w₁ ⊆ Icc u₀ u₁ := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hball : ∀ r ∈ Icc w₀ w₁, ζ (r + c) ∈ closure H ∩ ball (y₀ : ℂ) η := fun r hr => by
    refine ⟨Z.cl _ (hJ (hsub hr).2), ?_⟩
    have := hnear (hsub hr) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, le_max_right u₀ (t - ε / 2), min_le_right u₁ (t + ε / 2)])
    rwa [e0'] at this
  have hclH : ∀ z : ℂ, 0 ≤ z.im ↔ z ∈ closure H := fun z => by rw [show closure H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]; rfl
  have hv0 : a.pos (ρ y₀) = bb.pos (t + c) := by
    have a1 := hN.wall y₀ ⟨by linarith [hN.pos], by linarith [hN.pos]⟩
    have a2 := hsee (t + c) (hJ h1.le)
    rw [e0'] at a2
    exact OnePoint.coe_injective (a1.symm.trans a2)
  -- a common part of the own wall and the ray
  have hrg : ∀ {x y}, Co a.pos bb.pos x y → e = s ∧ T ≤ y := fun {x y} hC => by
    rw [pa, pb] at hC
    by_cases hes : e = s
    · subst hes
      exact ⟨rfl, (hl _ _ (mat_of_rule (G.ridge e) (G.ridge_w e) (fun _ _ => G.rule e) hC.symm)).1⟩
    · exact absurd hC (G.no_run hes)
  have hns : ¬ a.sameIn bb (ρ y₀) (t + c) := fun hin => by
    obtain ⟨x, -, y, hy, hC⟩ := co_back ((sameIn_iff Ra.path Rb.path (Ra.dom ▸ mem_univ _) (Rb.dom ▸ mem_univ _)).1 hin)
    linarith [(hrg hC).2]
  obtain ⟨n, hn⟩ := ang_diff (k := k) e s
  have hchart : MapsTo (l.chartAt (q i)) half (onSphere ⊤) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [G.at_cl (subset_closure hz)]
    exact ⟨_, by rw [N29_1.points_top]; trivial, rfl⟩
  have hf : ∀ V : Window, points V ⊆ H ∩ ball (y₀ : ℂ) η → restrictField V h = coordField V (localCoord (l.chartAt (q i))) B (chi k) g := fun V hV => by
    have hVH : points V ⊆ H := hV.trans inter_subset_left
    rw [D.field]
    exact N21_2.restrictField_pullAdd hVH D.diff D.inj (fun _ _ => by rw [N29_1.points_top]; trivial) (continuousOn_const.mul D.lift.1) g
  obtain ⟨d, AA, C, s', t', O, σ', hds, v₀, hv₀, hcase⟩ := exists_vis (S := S₀) (β := β) (σ := fun r => r + c) (t := t) (s₀ := w₀) (s₁ := w₁) (h := h) G.W.flow D.cont G.chart_inj hchart
    D.diff D.lift Ra.dom Ra.loc hN he (D.meet e _ hzS s _ huS) Rb.offset (n := n) (by rw [Rb.offset, Ra.offset]; exact hn) hη hf h0' h1' (by fun_prop)
    (fun x _ y _ h => by simpa using h) (fun r _ => Rb.dom ▸ mem_univ _) e0 ((hζc.mono ((Icc_subset_Icc_right h1'.le).trans hsub)).congr fun r hr => hβ r (hsub ⟨hr.1, hr.2.trans h1'.le⟩))
    (fun r hr => by
      have hr' : r ∈ Icc w₀ w₁ := ⟨hr.1, hr.2.trans h1'.le⟩
      rw [hβ r (hsub hr')]
      exact ⟨(hclH _).2 (hball r hr').1, hsee _ (hJ (hsub hr').2)⟩)
    (fun r hr z hz hzη e1 => by
      rw [hβ r (hsub hr)]
      exact hloc _ (hball r hr) _ ⟨(hclH _).1 hz, by rwa [mem_ball, dist_eq_norm]⟩ ((hsee _ (hJ (hsub hr).2)).trans e1.symm)) hns
  have hv₀' : v₀ ∈ Ico u₀ t := ⟨(le_max_left _ _).trans hv₀.1, hv₀.2⟩
  refine ⟨y₀, d, AA, C, s', t', O, σ', v₀, hv₀', ?_⟩
  rcases hcase with ⟨V, hM, hout⟩ | ⟨v₁, hv₁, D', V, hsg, hpos⟩
  · have := (hrg ((sameOut_iff Ra.path Rb.path (Ra.dom ▸ mem_univ _) (Rb.dom ▸ mem_univ _)).1 hout)).2
    exact .inl ⟨le_antisymm ht this, V, hM⟩
  right
  refine ⟨lt_of_le_of_ne ht fun hTt => ?_, v₁, ⟨hv₁.1, hv₁.2.trans (min_le_left _ _)⟩, D', V, hsg, hpos⟩
  -- after the merge the path is on the line
  have hes : e = s := by
    have h2 := Z.last.2
    rw [← hTt, e0', Complex.ofReal_re] at h2
    by_contra hne
    cases e <;> cases s <;> simp only [Side.sign] at he h2 <;> first | exact hne rfl | linarith
  obtain ⟨ε', hε', ρ', hρ0, hρb, hρc, hρm, hρw⟩ := V.rcn.wall
  have hlt := hv₁.1
  have hvu : v₁ ≤ u₁ := hv₁.2.trans (min_le_left _ _)
  have hvI : ∀ {r}, r ∈ Icc t v₁ → r ∈ Icc u₀ u₁ := fun hr => ⟨h0.le.trans hr.1, hr.2.trans hvu⟩
  have hvV : ∀ {r}, r ∈ Icc t v₁ → r ∈ Icc v₀ v₁ := fun hr => ⟨hv₀.2.le.trans hr.1, hr.2⟩
  have hre : ContinuousOn (fun r => (β r).re) (Icc t v₁) := Complex.continuous_re.comp_continuousOn (V.contβ.mono fun r hr => hvV hr)
  obtain ⟨v, hv, hvs⟩ : ∃ v ∈ Ioc t v₁, ∀ r ∈ Icc t v, (β r).re ∈ Icc (y₀ - ε') (y₀ + ε') := by
    obtain ⟨m', hm', h3⟩ := Metric.continuousWithinAt_iff.1 (hre t ⟨le_rfl, hlt.le⟩) ε' hε'
    refine ⟨min v₁ (t + m' / 2), ⟨lt_min hlt (by linarith), min_le_left _ _⟩, fun r hr => ?_⟩
    have := h3 ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2, min_le_right v₁ (t + m' / 2)])
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  have hvv : ∀ {r}, r ∈ Icc t v → r ∈ Icc t v₁ := fun hr => ⟨hr.1, hr.2.trans hv.2⟩
  have hmem : ∀ {r}, r ∈ Icc t v → r + c ∈ Icc T T₁ := fun {r} hr => ⟨by linarith [hr.1], hJ (hvI (hvv hr)).2⟩
  have hCo : Co AA.pos C.pos s' t' := by
    rw [← hρ0, ← V.time]
    have := co_mid (x := AA.pos) (y := C.pos) hv.1 (a := fun r => ρ' (β r).re) (b := σ') (hρc.comp (hre.mono fun r hr => hvv hr) hvs) (fun r hr r' hr' hrr => ?_)
      (V.cont.mono fun r hr => hvV (hvv hr)) (V.mono.mono fun r hr => hvV (hvv hr)) fun r hr => ?_
    · simpa only [← hy₀] using this
    · have h3 := Z.mono (hmem hr) (hmem hr') (show r + c < r' + c by linarith)
      simp only [← hβ r (hvI (hvv hr)), ← hβ r' (hvI (hvv hr'))] at h3
      have hd' : d.s = s := hds.trans hes
      have a1 := hvs r hr; have a2 := hvs r' hr'
      rw [hd'] at hρm
      cases s
      · simp only [Side.sign] at h3 hρm
        have := hρm a2 a1 (by linarith); simp only at this; linarith
      · simp only [Side.sign] at h3 hρm
        have := hρm a1 a2 (by linarith); simp only at this; linarith
    · have h3 := Z.aft _ (hmem hr)
      rw [← hβ r (hvI (hvv hr))] at h3
      have h4 : β r = ((β r).re : ℝ) := Complex.ext (by simp) (by simp [h3])
      have h5 := (V.mem r (hvV (hvv hr))).2.2
      rw [h4] at h5
      exact OnePoint.coe_injective ((hρw _ (hvs r hr)).2.symm.trans h5)
  have hsI : s' ∈ AA.I := hρ0 ▸ (hρw y₀ ⟨by linarith, by linarith⟩).1
  have htI : t' ∈ C.I := V.time ▸ (V.mem t ⟨hv₀.2.le, hlt.le⟩).2.1
  obtain ⟨N₁, hN₁, N₂, hN₂, h6⟩ := (((V.rule.2.1 _ _ hsg).2.2.2.2).1 hpos).2
  exact h6 s' (mem_of_mem_nhds hN₁) t' (mem_of_mem_nhds hN₂) ((sameOut_iff V.pathA V.pathC hsI htI).2 hCo)

end Pln
end IGBlueprint.Lib.N53_1Fin
