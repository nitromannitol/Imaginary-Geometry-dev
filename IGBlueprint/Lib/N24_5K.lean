import IGBlueprint.Lib.N24_5J

/-!
# Node 24.5, step 6: the path of a generated transient ray determines its trace

IG.tex 10240 ("giving equality of paths and their capacity codes"). If two raw curves have matching
cost `0`, every prefix of the first has the image of a prefix of the second, with matching end
points (`exists_match`; limits of near optimal matchings). For the raw paths of two generated
transient rays the prefixes are the traces `pt '' e.trace s` (`image_rawPath`); equal traces have
equal capacity times (`exp_le_of_reciprocalDisk` both ways), so `η` agrees (`eta_eq_of_path`).
With `U_eq_of_eta` this proves `PathProp` (`pathProp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel

attribute [local instance] sphMetric sph_secondCountable

local notation "I" => unitInterval

/-! ### Limits of matchings -/

theorem lim_pair {P P' : RawCurve} {x y : ℕ → I}
    (h : Tendsto (fun n => dist (P (x n)) (P' (y n))) atTop (𝓝 0)) :
    ∃ a b : I, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) ∧
      Tendsto (y ∘ φ) atTop (𝓝 b) ∧ P a = P' b := by
  obtain ⟨⟨a, b⟩, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun n => (x n, y n)) (fun _ => mem_univ _)
  have ha : Tendsto (x ∘ φ) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hlim
  have hb : Tendsto (y ∘ φ) atTop (𝓝 b) := (continuous_snd.tendsto _).comp hlim
  refine ⟨a, b, φ, hφ, ha, hb, ?_⟩
  have h1 : Tendsto (fun n => dist (P (x (φ n))) (P' (y (φ n)))) atTop
      (𝓝 (dist (P a) (P' b))) :=
    ((P.continuous.tendsto a).comp ha).dist ((P'.continuous.tendsto b).comp hb)
  have h2 := h.comp hφ.tendsto_atTop
  exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- **Prefixes of curves with matching cost zero.** -/
theorem exists_match {P P' : RawCurve} (hm : matchCost P P' = 0) (u : I) :
    ∃ v : I, P' v = P u ∧ P '' Iic u = P' '' Iic v := by
  choose E hE using fun n : ℕ =>
    exists_mc_lt (show matchCost P P' < 1 / ((n : ℝ) + 1) by rw [hm]; positivity)
  have hd : ∀ n x, dist (P x) (P' (E n x)) < 1 / ((n : ℝ) + 1) := fun n x =>
    dist_lt_of_mc (hE n) x
  have hd0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsq : ∀ {ψ : ℕ → ℕ}, StrictMono ψ → ∀ x : ℕ → I,
      Tendsto (fun n => dist (P (x n)) (P' (E (ψ n) (x n)))) atTop (𝓝 0) := fun hψ x =>
    squeeze_zero (fun _ => dist_nonneg) (fun n => (hd (_) (x n)).le) (hd0.comp hψ.tendsto_atTop)
  obtain ⟨a, v, φ, hφ, ha, hv, hav⟩ := lim_pair (x := fun _ => u) (y := fun n => E n u)
    (hsq strictMono_id fun _ => u)
  have hau : a = u := tendsto_nhds_unique ha tendsto_const_nhds
  subst hau
  refine ⟨v, hav.symm, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨b, w, ψ, hψ, hb, hw, hbw⟩ := lim_pair (x := fun _ => x) (y := fun n => E (φ n) x)
      (hsq hφ fun _ => x)
    have hbx : b = x := tendsto_nhds_unique hb tendsto_const_nhds
    subst hbx
    have hvψ : Tendsto (fun n => E (φ (ψ n)) a) atTop (𝓝 v) := hv.comp hψ.tendsto_atTop
    have hwv : w ≤ v := le_of_tendsto_of_tendsto' hw hvψ fun n => (E (φ (ψ n))).monotone hx
    exact ⟨w, hwv, hbw.symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    rcases eq_or_lt_of_le (show y ≤ v from hy) with rfl | hyv
    · exact ⟨a, Set.mem_Iic.2 (le_refl a), hav⟩
    have hev : ∀ᶠ n in atTop, y < E (φ n) a := hv.eventually (lt_mem_nhds hyv)
    obtain ⟨b, c, ψ, hψ, hb, hc, hbc⟩ := lim_pair (x := fun n => (E (φ n)).symm y)
      (y := fun _ => y) (by
        have := hsq hφ fun n => (E (φ n)).symm y
        simpa only [OrderIso.apply_symm_apply] using this)
    have hcy : c = y := tendsto_nhds_unique hc tendsto_const_nhds
    subst hcy
    refine ⟨b, le_of_tendsto hb ?_, hbc⟩
    filter_upwards [hψ.tendsto_atTop.eventually hev] with n hn
    have : E (φ (ψ n)) ((E (φ (ψ n))).symm c) < E (φ (ψ n)) a := by
      rw [OrderIso.apply_symm_apply]; exact hn
    exact ((E (φ (ψ n))).lt_iff_lt.1 this).le

/-! ### Prefixes of the raw path -/

theorem sig_log {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : N24_5Ray.sig (Real.log (x / (1 - x))) = x := by
  unfold N24_5Ray.sig
  rw [Real.exp_log (div_pos h0 (by linarith))]
  have h2 : (1 : ℝ) - x ≠ 0 := by linarith
  have h3 : 1 + x / (1 - x) = 1 / (1 - x) := by field_simp; ring
  rw [h3]
  field_simp

theorem image_rawPath {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (s : ℝ) :
    (N24_5Ray.rawPath hg ht) '' Iic ⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩ = pt '' e.trace s := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : (x : ℝ) ≤ N24_5Ray.sig s := hx
    show N24_5Ray.pathFun e x ∈ _
    unfold N24_5Ray.pathFun
    split_ifs with h0 h1
    · exact ⟨0, mem_insert _ _, rfl⟩
    · refine ⟨e.η (Real.log (x / (1 - x))), mem_insert_of_mem _ ⟨_, ?_, rfl⟩, rfl⟩
      show Real.log (x / (1 - x)) ≤ s
      have hpos : 0 < (x : ℝ) := lt_of_not_ge h0
      rw [← N24_5Ray.sig_strictMono.le_iff_le, sig_log hpos h1]
      exact hx'
    · exact absurd (lt_of_le_of_lt hx' (N24_5Ray.sig_lt_one s)) h1
  · rintro ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨r, hr, rfl⟩
    · refine ⟨0, (show (0 : I) ≤ ⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩ from
        (N24_5Ray.sig_pos s).le), ?_⟩
      show N24_5Ray.pathFun e 0 = pt 0
      exact N24_5Ray.pathFun_zero e
    · refine ⟨⟨N24_5Ray.sig r, N24_5Ray.sig_mem r⟩, ?_, N24_5Ray.pathFun_sig e r⟩
      show N24_5Ray.sig r ≤ N24_5Ray.sig s
      exact N24_5Ray.sig_strictMono.monotone hr

theorem rawPath_sig {e : PlaneRay} (hg : e.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ)) (s : ℝ) :
    N24_5Ray.rawPath hg ht ⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩ = pt (e.η s) :=
  N24_5Ray.pathFun_sig e s

/-- **The path of a generated transient ray determines `η`.** -/
theorem eta_eq_of_path {e e' : PlaneRay} (hg : e.generated) (hg' : e'.generated)
    (ht : Tendsto e.η atTop (Bornology.cobounded ℂ))
    (ht' : Tendsto e'.η atTop (Bornology.cobounded ℂ)) (h : e.path = e'.path) : e.η = e'.η := by
  set P := N24_5Ray.rawPath hg ht
  set P' := N24_5Ray.rawPath hg' ht'
  have hm : matchCost P P' = 0 := matchCost_zero_of_eq (by
    rw [← N24_5Ray.path_eq_ofRaw, ← N24_5Ray.path_eq_ofRaw, h])
  funext s
  obtain ⟨v, hv, himg⟩ := exists_match hm ⟨N24_5Ray.sig s, N24_5Ray.sig_mem s⟩
  rw [rawPath_sig] at hv
  rw [image_rawPath] at himg
  -- `v` is an interior time
  have hv1 : (v : ℝ) < 1 := by
    refine lt_of_le_of_ne v.2.2 fun h1 => ?_
    have : v = 1 := Subtype.ext h1
    rw [this] at hv
    have hp : P' 1 = pole := by
      show N24_5Ray.pathFun e' 1 = pole
      unfold N24_5Ray.pathFun
      simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, lt_irrefl, ↓reduceIte]
    rw [hp] at hv
    exact OnePoint.coe_ne_infty _ hv.symm
  have hv0 : 0 < (v : ℝ) := by
    refine lt_of_le_of_ne v.2.1 fun h0 => ?_
    have hv0' : v = 0 := Subtype.ext h0.symm
    rw [hv0'] at himg
    have hz : ∀ r ≤ s, e.η r = 0 := by
      intro r hr
      have : pt (e.η r) ∈ P' '' Iic 0 := by
        rw [← himg]; exact ⟨e.η r, mem_insert_of_mem _ ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨x, hx, hxe⟩ := this
      have hx0 : x = 0 := le_antisymm hx (show (0 : I) ≤ x from x.2.1)
      rw [hx0] at hxe
      have hp0 : P' 0 = pt 0 := N24_5Ray.pathFun_zero e'
      rw [hp0] at hxe
      exact (OnePoint.coe_injective hxe).symm
    exact N24_5Ray.not_const_eta hg (show s - 1 < s by linarith) fun x hx => by
      rw [hz x hx.2, hz (s - 1) (by linarith)]
  set s' := Real.log ((v : ℝ) / (1 - v))
  have hvs : v = ⟨N24_5Ray.sig s', N24_5Ray.sig_mem s'⟩ := Subtype.ext (sig_log hv0 hv1).symm
  rw [hvs, image_rawPath] at himg
  rw [hvs, rawPath_sig] at hv
  have htr : e.trace s = e'.trace s' := OnePoint.coe_injective.image_injective himg
  -- equal traces have equal capacity times
  have h1 := (N24_5Scale.inv_spec hg s).1
  have h2 := (N24_5Scale.inv_spec hg' s').1
  rw [← htr] at h2
  have hK := N24_5Ray.zero_mem_trace e s
  have hss : s = s' := by
    have a1 := N24_5Ray.exp_le_of_reciprocalDisk hK h1 h2
    have a2 := N24_5Ray.exp_le_of_reciprocalDisk hK h2 h1
    have := Real.exp_injective (le_antisymm a1 a2)
    linarith
  rw [← hss] at hv
  exact (OnePoint.coe_injective hv).symm

/-- **`PathProp` holds.** -/
theorem pathProp : PathProp := by
  intro e e' hg hg' ht ht' hn hn' h
  have hη := eta_eq_of_path hg hg' ht ht' h
  exact ⟨U_eq_of_eta hg hg' hn hn' hη, hη⟩

/-! ### Node 24.5 -/

theorem main' (p : Seed) (hp : p.good)
    {lt : WPField p.r → PlaneRay → PlaneRay → Prop}
    (hlt : MeasurableSet {z : WPField p.r × PlaneRay × PlaneRay | lt z.1 z.2.1 z.2.2})
    {Q : WPField p.r → Measure PlaneRay} (hQ : Given (entrance p) Prod.snd Prod.fst Q)
    (hcl : ∀ᵐ h ∂wpField p.r,
      (∀ᵐ x ∂(Q h).prod (Q h),
        ¬ (lt h x.1 x.2 ∧ lt h x.2 x.1) ∧
        (¬ lt h x.1 x.2 → ¬ lt h x.2 x.1 → STail x.1.path x.2.path) ∧
        (lt h x.1 x.2 ↔ lt (dField p h) (dRay x.1) (dRay x.2))) ∧
      (∀ᵐ x ∂(Q h).prod ((Q h).prod (Q h)),
        lt h x.1 x.2.1 → lt h x.2.1 x.2.2 → lt h x.1 x.2.2))
    (hmix : HasLawOn (entrance p) (fun x : PlanePair p => (dRay x.1, dField p x.2))
        (entrance p) ∧
      ∀ A B : Set (PlanePair p), MeasurableSet A → MeasurableSet B →
        Tendsto (fun n : ℕ => (entrance p).real
            (A ∩ ((fun x : PlanePair p => (dRay x.1, dField p x.2))^[n]) ⁻¹' B))
          atTop (𝓝 ((entrance p).real A * (entrance p).real B))) :
    PlaneGraph p ∧ Recovers (entrance p) Prod.snd Prod.fst :=
  main p hp shrinkProp pathProp hlt hQ hcl hmix

end IGBlueprint.Lib.N24_5
