import IGBlueprint.Lib.N72_8FinTtlDefs
import IGBlueprint.Lib.N72_8FinTtlFol
import IGBlueprint.Lib.N72_5FinWrd

/-!
# Node 72.8, `TurnPlane`: the stage follows the turned path of the partner

`run_of`: from `SideStep` and `LocalGo`, the path `XR` of the partner follows the stage `Y` through `Γ`, up to the time `t₁`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Ttl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N72_8Fin.Tsn (Fol FullS StS Match LocalGo CapSlit)

/-- The lowered word has no new mark but the root. -/
theorem low_marks {k d : ℝ} {v : Word} {x : ℝ} (h0 : x ≠ 0) (hx : x ∉ v.marks) : x ∉ (Tsn.low k d v).marks := fun h => by
  rcases N72_5Fin.marks_side.1 h with h1 | ⟨s, b, h1⟩
  · exact h0 h1
  · refine hx (N72_5Fin.marks_side.2 (Or.inr ⟨s, b, ?_⟩))
    cases s
    · rcases List.mem_cons.1 (show (x, b) ∈ (0, d / lam k) :: v.left from h1) with h2 | h2
      · exact absurd (congrArg Prod.fst h2) h0
      · exact h2
    · rcases List.mem_cons.1 (show (x, b) ∈ (0, -(d / lam k)) :: v.right from h1) with h2 | h2
      · exact absurd (congrArg Prod.fst h2) h0
      · exact h2

/-- The closed half disc without its arc. -/
def cap (r : ℝ) : Set ℂ := {z | 0 ≤ z.im ∧ ‖z‖ < r}

theorem half_sub {r : ℝ} : halfDisk r ⊆ cap r := fun z hz => ⟨le_of_lt hz.1, by simpa using hz.2⟩

theorem real_sub {r : ℝ} {J : Set ℝ} (hJ : J ⊆ Ioo (-r) r) : Complex.ofReal '' J ⊆ cap r := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨by simp, by rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact hJ hx⟩

/-- Two clocks which agree on an overlap are glued. -/
theorem fol_glue {Φ : ℂ → ℂ} {D : Set ℂ} {X Y : Stage} {σ σ' : ℝ → ℝ} {o₁ o o₂ : ℝ} (h1 : o₁ ∈ Ioo 0 o) (h2 : o < o₂) (hF : Fol Φ D X Y σ (Icc 0 o))
    (hF' : Fol Φ D X Y σ' (Icc o₁ o₂)) (he : EqOn σ' σ (Icc o₁ o)) : ∃ τ, τ 0 = σ 0 ∧ Fol Φ D X Y τ (Icc 0 o₂) := by
  set τ : ℝ → ℝ := fun u => if u ≤ o then σ u else σ' u with hτ
  have e1 : EqOn τ σ (Icc 0 o) := fun u hu => ite_eq_left hu.2
  have e2 : EqOn τ σ' (Icc o₁ o₂) := fun u hu => by
    by_cases h : u ≤ o
    · exact (ite_eq_left h).trans (he ⟨hu.1, h⟩).symm
    · exact ite_eq_right h
  have G1 := hF.congr e1
  have G2 := hF'.congr e2
  refine ⟨τ, e1 ⟨le_rfl, (h1.1.trans h1.2).le⟩, ?_, ?_, fun u hu => ?_, fun u hu => ?_⟩
  · intro u hu
    rcases lt_or_ge u o with h | h
    · refine (G1.1 u ⟨hu.1, h.le⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with x hx hx' using ⟨hx.1, le_of_lt hx'⟩
    · refine (G2.1 u ⟨h1.2.le.trans h, hu.2⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (h1.2.trans_le h))] with x hx hx' using ⟨le_of_lt hx', hx.2⟩
  · have hu : Icc 0 o ∪ Icc o o₂ = Icc 0 o₂ := Icc_union_Icc_eq_Icc (h1.1.trans h1.2).le h2.le
    rw [← hu]
    exact G1.2.1.union (G2.2.1.mono (Icc_subset_Icc h1.2.le le_rfl)) ⟨⟨(h1.1.trans h1.2).le, le_rfl⟩, fun x hx => hx.2⟩ ⟨⟨le_rfl, h2.le⟩, fun x hx => hx.1⟩
  · by_cases h : u ≤ o
    · exact G1.2.2.1 ⟨hu.1, h⟩
    · exact G2.2.2.1 ⟨h1.2.le.trans (not_le.1 h).le, hu.2⟩
  · by_cases h : u ≤ o
    · exact G1.2.2.2 u ⟨hu.1, h⟩
    · exact G2.2.2.2 u ⟨h1.2.le.trans (not_le.1 h).le, hu.2⟩

/-- Shortly before the time `o` the path is in a given neighbourhood of its point. -/
theorem back_in {k : ℝ} {w : Word} {Y : Stage} {g : HField} (hY : Nice k w Y g) {o : ℝ} (ho : o ∈ Ioo (0 : ℝ) 1) {B : Set ℂ}
    (hB : B ∈ 𝓝[{z | 0 ≤ z.im}] (tr Y o)) : ∃ o₁ ∈ Ioo 0 o, ∀ u ∈ Icc o₁ o, tr Y u ∈ B := by
  have ho' : o ∈ Ico (0 : ℝ) 1 := ⟨ho.1.le, ho.2⟩
  have h1 : Tendsto (tr Y) (𝓝[Ico 0 1] o) (𝓝[{z | 0 ≤ z.im}] (tr Y o)) :=
    tendsto_nhdsWithin_iff.2 ⟨hY.tr_cont o ho', by filter_upwards [self_mem_nhdsWithin] with u hu using (hY.pt_tr hu).2⟩
  have h2 : {u | tr Y u ∈ B} ∈ 𝓝 o := by
    have := h1 hB
    rwa [mem_map, nhdsWithin_eq_nhds.2 (Ico_mem_nhds ho.1 ho.2)] at this
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨max (o / 2) (o - ε / 2), ⟨lt_max_of_lt_left (by linarith [ho.1]), max_lt (by linarith [ho.1]) (by linarith)⟩, fun u hu => h3 ?_⟩
  rw [Real.ball_eq_Ioo]
  exact ⟨by linarith [(le_max_right (o / 2) (o - ε / 2)).trans hu.1], by linarith [hu.2]⟩

/-- A half ball about a point of `J` is in `W ∪ J`. -/
theorem nhd_real {k : ℝ} {w v : Word} {g h : HField} {Φ : ℂ → ℂ} {b : ℂ → ℝ} {W : Set ℂ} {J : Set ℝ} (hM : Match k w v g h Φ b W J) {x : ℝ} (hx : x ∈ J) :
    W ∪ Complex.ofReal '' J ∈ 𝓝[{z | 0 ≤ z.im}] (x : ℂ) := by
  obtain ⟨r, hr, h1, h2⟩ := hM.nhd x hx
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x : ℂ) hr)] with z hz hz'
  rcases (show 0 ≤ z.im from hz).eq_or_lt with h0 | h0
  · refine Or.inr ⟨z.re, h2 ?_, Complex.ext (by simp) (by simpa using h0)⟩
    have h3 : |(z - x).re| < r := (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using hz')
    rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at h3
    exact ⟨by linarith, by linarith⟩
  · exact Or.inl (h1 ⟨h0, hz'⟩)

/-- **The stage follows the turned path**, up to the time `t₁`. -/
theorem run_of (hS : SideStep) (hL : LocalGo) {k : ℝ} (hk : flowing k) {E₀ : Set StS} (hE₀ : FullS k E₀) : ∃ E₁, FullS k E₁ ∧ E₁ ⊆ E₀ ∧ ∀ d, 0 < d → d < 2 * lam k →
    ∀ v XL XR h', v.legal → (Tsn.low k d v).legal → Clean k v → Turned E₁ k d v h' XL XR → ∀ w Y g, (w, (Y, g)) ∈ E₁ →
      ∀ ℋ Γ a r q T₁ t t₁ y₀ ν, CapSlit k d ℋ v XL h' w Y g Γ a r q T₁ t t₁ y₀ ν → ∃ σ, σ 0 = 0 ∧ Fol Γ (cap r) Y XR σ (Icc 0 t₁) := by
  obtain ⟨En, hEn, hn⟩ := exists_nice hk
  obtain ⟨Eg, hEg, hg⟩ := hL k hk
  have hfull : FullS k (E₀ ∩ (En ∩ Eg)) := ⟨hE₀.1.inter (hEn.1.inter hEg.1), fun w hw => by
    filter_upwards [hE₀.2 w hw, hEn.2 w hw, hEg.2 w hw] with z h1 h2 h3 using ⟨h1, h2, h3⟩⟩
  obtain ⟨E₁, hE₁, hsub, hside⟩ := hS k hk _ hfull
  refine ⟨E₁, hE₁, fun p hp => (hsub hp).1, fun d hd hd' v XL XR h' hv hlow hcl hT w Y g hY ℋ Γ a r q T₁ t t₁ y₀ ν hC => ?_⟩
  obtain ⟨ht0, htt, ht1, ρ, hρ, hstay⟩ := hC.stay
  have hr := hC.rad
  set R := (ρ + r) / 2 with hRd
  have hR : R ∈ Ioo 0 r := ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hρR : ρ < R := by linarith [hρ.2]
  obtain ⟨vP, XP, gP, hP, hop, Φ, b, W, J, hM, h0J, hΦ0, hWs, hJs, hcov, c, c', hc, hc', hinv, hiff⟩ :=
    hside d hd hd' v XL XR h' hv hlow hcl hT w Y g hY ℋ Γ a r q T₁ t t₁ y₀ ν hC R hR
  have nY := hn _ _ _ (hsub hY).2.1
  have nR := hn _ _ _ (hsub hT.2.1).2.1
  have gY := (hsub hY).2.2
  have gR := (hsub hT.2.1).2.2
  have hR1 : XR.path.run 1 = pole := hT.2.2.2.2.2.1.2.1
  have hsubD : W ∪ Complex.ofReal '' J ⊆ cap r := union_subset (hWs.trans half_sub) (real_sub hJs)
  -- from the pocket back to the plane
  have toR : ∀ {σ : ℝ → ℝ} {I : Set ℝ}, Fol Φ (W ∪ Complex.ofReal '' J) Y XP σ I → Fol Γ (cap r) Y XR (c ∘ σ) I := fun {σ I} hF => by
    refine ⟨hc.cont.comp hF.1 hF.2.2.1, fun u hu u' hu' h => hc.mono (hF.2.2.1 hu) (hF.2.2.1 hu') (hF.2.1 hu hu' h), fun u hu => hc.maps (hF.2.2.1 hu), fun u hu => ?_⟩
    obtain ⟨z, h1, h2, h3⟩ := hF.2.2.2 u hu
    exact ⟨z, hsubD h1, h2, (hiff _ (hF.2.2.1 hu) z h1).1 h3⟩
  have ht1I : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨ht0.trans htt, ht1⟩
  have hin : ∀ u ∈ Icc 0 t₁, tr Y u ∈ cap r ∧ ‖tr Y u‖ < ρ := fun u hu => by
    obtain ⟨z, h1, h2, h3⟩ := hstay u hu
    rw [tr_pt h3]; exact ⟨⟨h1, h2.trans hρ.2⟩, h2⟩
  refine fol_upto nY nR hR1 ht1I (fun u hu => (hin u hu).1) hC.cont ?_ ?_
  · obtain ⟨o, ho, σ, h1, h2⟩ := (hg w vP Y XP g gP gY hP.2.2 Φ b W J hM).1 h0J hΦ0 hop
    exact ⟨o, ho, c ∘ σ, by simp only [Function.comp, h1, hc.zero], toR h2⟩
  · intro o ho σ hσ hF
    have ho1 : o ∈ Ioo (0 : ℝ) 1 := ⟨ho.1, ho.2.trans ht1⟩
    have hoI : o ∈ Icc 0 t₁ := ⟨ho.1.le, ho.2.le⟩
    have hoo : o ∈ Icc 0 o := ⟨ho.1.le, le_rfl⟩
    obtain ⟨hp, him⟩ := nY.pt_tr (Ioo_subset_Ico_self ho1)
    have hz0 : tr Y o ≠ 0 := fun h => by
      rw [h, ← nY.start] at hp
      exact ho.1.ne' (nY.inj (Ioo_subset_Ico_self ho1) ⟨le_rfl, one_pos⟩ hp)
    have hσo : σ o ∈ Ioo (0 : ℝ) 1 := ⟨by rw [← hσ]; exact hF.2.1 ⟨le_rfl, ho.1.le⟩ hoo ho.1, (hF.2.2.1 hoo).2⟩
    have hXo : XR.path.run (σ o) = pt (Γ (tr Y o)) := by
      obtain ⟨z, -, h1, h2⟩ := hF.2.2.2 o hoo
      rw [h2, tr_pt h1]
    -- the end of the step, from a chart
    have fin : ∀ {w' : Word} {X' : Stage} {g' : HField} {Φ' : ℂ → ℂ} {b' : ℂ → ℝ} {W' : Set ℂ} {J' : Set ℝ} {σ₁ e : ℝ → ℝ}, (w', (X', g')) ∈ Eg →
        Match k w w' g g' Φ' b' W' J' → (∀ {σ : ℝ → ℝ} {I : Set ℝ}, Fol Φ' (W' ∪ Complex.ofReal '' J') Y X' σ I → Fol Γ (cap r) Y XR (e ∘ σ) I) → ∀ o₁ ∈ Ioo 0 o,
        Fol Φ' (W' ∪ Complex.ofReal '' J') Y X' σ₁ (Icc o₁ o) → EqOn (e ∘ σ₁) σ (Icc o₁ o) → ∃ o₂ > o, ∃ σ', σ' 0 = 0 ∧ Fol Γ (cap r) Y XR σ' (Icc 0 o₂) := by
      intro w' X' g' Φ' b' W' J' σ₁ e hw' hM' hto o₁ ho₁ hF₁ he
      obtain ⟨o₂, ho₂, σ₂, h1, h2⟩ := (hg w w' Y X' g g' gY hw' Φ' b' W' J' hM').2 o ho1 o₁ ho₁ σ₁ hF₁
      obtain ⟨τ, h3, h4⟩ := fol_glue ho₁ ho₂.1 hF (hto h2) (fun u hu => by simp only [Function.comp, h1 hu]; exact he hu)
      exact ⟨o₂, ho₂.1, τ, by rw [h3, hσ], h4⟩
    by_cases hx : (tr Y o).im = 0 ∧ (tr Y o).re < 0
    · -- a contact with the base ahead: go on in the pocket
      set x := (tr Y o).re with hxd
      have hzx : tr Y o = (x : ℂ) := Complex.ext (by simp [hxd]) (by simp [hx.1])
      have hxR : x ∈ Ioo (-R) 0 := by
        have h1 := (hin o hoI).2
        rw [hzx, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1
        exact ⟨by linarith [h1.1], hx.2⟩
      have hxJ : x ∈ J := by
        rcases hcov x hxR with h | h | h
        · exact h
        · exact absurd (by rw [hp, hzx]; rfl) (h o ho1)
        · exact absurd (by rw [hXo, hzx]) (h _ hσo)
      obtain ⟨o₁, ho₁, h1⟩ := back_in nY ho1 (B := W ∪ Complex.ofReal '' J) (by rw [hzx]; exact nhd_real hM hxJ)
      have hI : Icc o₁ o ⊆ Icc 0 o := Icc_subset_Icc ho₁.1.le le_rfl
      refine fin (σ₁ := c' ∘ σ) (e := c) hP.2.2 hM (fun h => toR h) o₁ ho₁ ⟨hc'.cont.comp (hF.1.mono hI) (hF.2.2.1.mono_left hI),
        fun u hu u' hu' h => hc'.mono (hF.2.2.1 (hI hu)) (hF.2.2.1 (hI hu')) (hF.2.1 (hI hu) (hI hu') h), fun u hu => hc'.maps (hF.2.2.1 (hI hu)), fun u hu => ?_⟩
        (fun u hu => (hinv _ (hF.2.2.1 (hI hu))).1)
      obtain ⟨z, -, h2, h3⟩ := hF.2.2.2 u (hI hu)
      have h4 := h1 u hu
      rw [tr_pt h2] at h4
      refine ⟨z, h4, h2, (hiff _ (hc'.maps (hF.2.2.1 (hI hu))) z h4).2 ?_⟩
      show XR.path.run (c (c' (σ u))) = _
      rw [(hinv _ (hF.2.2.1 (hI hu))).1, h3]
    · -- off the base ahead: go on in the plane
      have hM' : Match k w (Tsn.low k d v) g (shift h' (-d)) Γ a (halfDisk r) (Ioo 0 r \ w.marks) := by
        have hJD : Complex.ofReal '' (Ioo 0 r \ w.marks) ⊆ cap r := real_sub fun x hx => ⟨by linarith [hx.1.1], hx.1.2⟩
        have hop' : IsOpen (Ioo 0 r \ w.marks) := isOpen_Ioo.sdiff (N7_1H.finite_marks w).isClosed
        refine ⟨QuantumZipper.isOpen_H.inter isOpen_ball, inter_subset_left, hC.diff, hC.inj.mono (union_subset half_sub hJD), hC.maps, hC.lift, hC.fld, fun x hx => ?_,
          hC.cont.mono (union_subset half_sub hJD), fun x hx => ?_, fun x hx _ => ⟨hx.2, ?_⟩⟩
        · obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 hop' x hx
          rw [Real.ball_eq_Ioo] at h1
          refine ⟨min ε (r - x), lt_min hε (by linarith [hx.1.2]), fun z hz => ⟨hz.1, ?_⟩, (Ioo_subset_Ioo (by linarith [min_le_left ε (r - x)]) (by linarith [min_le_left ε (r - x)])).trans h1⟩
          have h2 : dist z x < r - x := (mem_ball.1 hz.2).trans_le (min_le_right _ _)
          have h3 : dist (x : ℂ) 0 = x := by simp [abs_of_pos hx.1.1]
          exact mem_ball.2 (by linarith [dist_triangle z (x : ℂ) 0])
        · obtain ⟨h1, h2, h3, -⟩ := hC.behind x hx.1
          exact ⟨h1, h3, ⟨fun _ => h2, fun _ => hx.1.1⟩, ⟨fun h => absurd h (not_lt.2 hx.1.1.le), fun h => absurd h (not_lt.2 h2.le)⟩⟩
        · obtain ⟨h1, h2, h3, -⟩ := hC.behind x hx.1
          exact low_marks h2.ne' (hcl _ h2).1
      obtain ⟨o₁, ho₁, h1⟩ : ∃ o₁ ∈ Ioo 0 o, ∀ u ∈ Icc o₁ o, tr Y u ∈ halfDisk r ∪ Complex.ofReal '' (Ioo 0 r \ w.marks) := by
        refine back_in nY ho1 ?_
        rcases him.eq_or_lt with h0 | h0
        · set x := (tr Y o).re with hxd
          have hzx : tr Y o = (x : ℂ) := Complex.ext (by simp [hxd]) (by simp [← h0])
          have hx0 : 0 < x := lt_of_le_of_ne (not_lt.1 fun h => hx ⟨h0.symm, h⟩) fun h => hz0 (by rw [hzx, ← h]; simp)
          have hxr : x < r := by
            have h1 := (hin o hoI).1.2
            rw [hzx, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1; exact h1.2
          rw [hzx]
          refine nhd_real hM' ⟨⟨hx0, hxr⟩, fun hm => nY.passive .right _ _ hC.back x ⟨hx0, hxr⟩ hm o ho1 (by rw [hp, hzx]; rfl)⟩
        · refine mem_nhdsWithin_of_mem_nhds (mem_of_superset ((QuantumZipper.isOpen_H.inter isOpen_ball).mem_nhds ⟨h0, ?_⟩) subset_union_left)
          simpa using (hin o hoI).1.2
      have hI : Icc o₁ o ⊆ Icc 0 o := Icc_subset_Icc ho₁.1.le le_rfl
      refine fin (σ₁ := σ) (e := id) gR hM' (fun h => ⟨h.1, h.2.1, h.2.2.1, fun u hu => ?_⟩) o₁ ho₁ ⟨hF.1.mono hI, hF.2.1.mono hI, hF.2.2.1.mono_left hI, fun u hu => ?_⟩ (fun u _ => rfl)
      · obtain ⟨z, h2, h3, h4⟩ := h.2.2.2 u hu
        exact ⟨z, union_subset half_sub (real_sub fun x hx => ⟨by linarith [hx.1.1], hx.1.2⟩) h2, h3, h4⟩
      · obtain ⟨z, -, h2, h3⟩ := hF.2.2.2 u (hI hu)
        have h4 := h1 u hu
        rw [tr_pt h2] at h4
        exact ⟨z, h4, h2, h3⟩

end IGBlueprint.Lib.N72_8Fin.Ttl
