import IGBlueprint.Lib.N63_3FinRpr

/-!
# Node 63.3: the step `ReturnStep`

`Hos.par`: the completion is a parametrization of the completed curve. `Hos.opens`: it runs along the line on no interval. `Hos.before`: just before a contact
against the wall it is inside. **`returnStep_of`**: the step `ReturnStep`, from the repaired 25.6 (regular landing).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit width_pos)
open IGBlueprint.Lib.N59_2Fin (hf)
open IGBlueprint.Lib.N62_8Fin (Sample)

/-- The times after the landing. -/
theorem tim_split {a : Arrival} {t : ℝ} (h1 : 1 < t) (h2 : t ≤ ze a) : ∃ j ≤ a.turns, ∃ r ∈ Ioc (0 : ℝ) 1, t = j + 1 + r := by
  have h3 : 2 ≤ ⌈t⌉₊ := by
    have : 1 < ⌈t⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
    omega
  have h4 : ⌈t⌉₊ ≤ a.turns + 2 := Nat.ceil_le.2 (by unfold ze at h2; push_cast; exact h2)
  obtain ⟨j, hj⟩ : ∃ j, ⌈t⌉₊ = j + 2 := ⟨⌈t⌉₊ - 2, by omega⟩
  obtain ⟨h5, h6⟩ := (Nat.ceil_eq_iff (by omega)).1 hj
  push_cast at h5 h6
  exact ⟨j, by omega, t - (j + 1), ⟨by linarith, by linarith⟩, by ring⟩

namespace Hos

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side} (h : Hos S d u s)
include h

theorem rep : Rep (arr d u s) := rep_of h.lan

theorem stem_in {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : zr (arr d u s) t ∈ half := by
  unfold zr; rw [ite_eq_left ht.2.le]; exact h.slit.inner ⟨t, ht, rfl⟩

/-- A copy is at infinity only at its end. -/
theorem cop_ne {j : ℕ} (hj : j ≤ (arr d u s).turns) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : nmap (arr d u s) j ((nrun (arr d u s) j).run r) ≠ pole := by
  obtain ⟨X, H⟩ := h.lan.str j hj
  replace H : Str (dual d.K) S (nwrd (arr d u s) j) (nlyr (arr d u s) j) (nrun (arr d u s) j) X := H
  have hne : (nrun (arr d u s) j).run r ≠ pole := by rw [← H.path]; exact H.good.finite r ⟨hr.1.le, hr.2⟩
  rcases N5_2Fin.closure_half_cases' (h.rep.run_cl hj ⟨hr.1.le, hr.2.le⟩) with ⟨z, hz, e⟩ | hin | ⟨x, hx⟩
  · rw [← e, (nmap_pt h.slit j hz).1]; exact OnePoint.coe_ne_infty _
  · exact absurd hin hne
  · rw [hx, nmap_vv (h.run_ne H hj hr hx).2.1, h.slit.f_real]; exact OnePoint.coe_ne_infty _

/-- **The completion is a parametrization of the completed curve.** -/
theorem par : Par (zr (arr d u s)) (ze (arr d u s)) (completed (arr d u s)) := by
  have R := h.rep
  have hpos : 0 < ze (arr d u s) := by unfold ze; positivity
  refine ⟨hpos, R.cont, fun t ht => ?_, ?_, R.last, fun t ht he => ?_⟩
  · rcases le_or_gt t 1 with h1 | h1
    · unfold zr; rw [ite_eq_left h1]; exact (h.slit.trace_sub ⟨t, ⟨ht.1, h1⟩, rfl⟩).1
    · obtain ⟨j, hj, r, hr, rfl⟩ := tim_split h1 ht.2
      rw [zr_cop _ j hr]; exact nmap_maps h.slit j (R.run_cl hj ⟨hr.1.le, hr.2⟩)
  · refine (N63_6Fin.joined_completed (arr d u s)).trans ((R.joined_zr le_rfl).trans (N1_2.ofFun_congr fun x _ => ?_))
    congr 2; unfold ze; push_cast; ring
  · rcases le_or_gt t 1 with h1 | h1
    · unfold zr at he; rw [ite_eq_left h1] at he
      exact absurd he (h.slit.trace_sub ⟨t, ⟨ht.1, h1⟩, rfl⟩).2
    · obtain ⟨j, hj, r, hr, rfl⟩ := tim_split h1 ht.2
      rw [zr_cop _ j hr] at he
      rcases hr.2.lt_or_eq with h2 | rfl
      · exact absurd he (h.cop_ne hj ⟨hr.1, h2⟩)
      · rcases hj.lt_or_eq with h3 | rfl
        · rw [R.end_mid h3] at he; exact absurd he (OnePoint.coe_ne_infty _)
        · unfold ze; ring

/-- **The completion runs along the line on no interval.** -/
theorem opens : Opens (zr (arr d u s)) (ze (arr d u s)) := by
  intro T hT T' hTT
  rcases lt_or_ge T 1 with h1 | h1
  · obtain ⟨r, h2, h3⟩ := exists_between (lt_min hTT h1)
    exact ⟨r, ⟨h2, h3.trans_le (min_le_left _ _)⟩, h.stem_in ⟨hT.1.trans_lt h2, h3.trans_le (min_le_right _ _)⟩⟩
  · -- the copy after the time `T`
    obtain ⟨j, hj, r, hr, e⟩ : ∃ j ≤ (arr d u s).turns, ∃ r ∈ Ico (0 : ℝ) 1, T = j + 1 + r := by
      have h2 : 1 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      have h3 := Nat.floor_le hT.1
      have h4 := Nat.lt_floor_add_one T
      obtain ⟨j, hj⟩ : ∃ j, ⌊T⌋₊ = j + 1 := ⟨⌊T⌋₊ - 1, by omega⟩
      rw [hj] at h3 h4; push_cast at h3 h4
      have h5 : (j : ℝ) < (((arr d u s).turns + 1 : ℕ) : ℝ) := by have := hT.2; unfold ze at this; push_cast; linarith
      exact ⟨j, by have : j < (arr d u s).turns + 1 := by exact_mod_cast h5
                   omega, T - (j + 1), ⟨by linarith, by linarith⟩, by ring⟩
    obtain ⟨X, H⟩ := h.lan.str j hj
    set t' := min (T' - (j + 1)) ((r + 1) / 2) with ht'
    have h2 : r < t' := lt_min (by linarith) (by linarith [hr.2])
    have h3 : t' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hr.2])
    obtain ⟨q, hq, hq'⟩ := H.good.leaves r t' hr.1 h2 h3
    rw [H.path] at hq'
    have h4 := min_le_left (T' - (j + 1 : ℝ)) ((r + 1) / 2)
    refine ⟨j + 1 + q, ⟨by linarith [hq.1], by linarith [hq.2]⟩, ?_⟩
    rw [zr_cop _ j ⟨hr.1.trans_lt hq.1, (hq.2.trans h3).le⟩]
    exact h.half_maps j hq'

/-- **Just before a contact against the wall** the completion is inside. -/
theorem before {t r : ℝ} (hag : Agn (arr d u s) t) (hr : r < t) (hno : ∀ q ∈ Ioo r t, ¬ Agn (arr d u s) q) :
    ∃ r' ∈ Ico r t, ∀ q ∈ Ioo r' t, zr (arr d u s) q ∈ half := by
  rcases hag with ⟨rfl, -⟩ | ⟨ρ, hρ, rfl, x, p, hx, hp, hxp⟩
  · exact ⟨max r 0, ⟨le_max_left _ _, max_lt hr one_pos⟩, fun q hq => h.stem_in ⟨(le_max_right _ _).trans_lt hq.1, hq.2⟩⟩
  obtain ⟨X, H⟩ := h.lan.str _ le_rfl
  replace H : Str (dual d.K) S (nwrd (arr d u s) (arr d u s).turns) (nlyr (arr d u s) (arr d u s).turns) (nrun (arr d u s) (arr d u s).turns) X := H
  obtain ⟨x0, hO, hfar⟩ := h.run_ne H le_rfl hρ hx
  have hO' : ∀ y, Oki (arr d u s) (arr d u s).turns y := fun y hj => absurd hj (lt_irrefl _)
  have S0 := h.slit
  have hs := sgn_mul (arr d u s).chosen
  -- the point is genuine
  have hv : ∀ y, (arr d u s).chosen.sign*(vv (arr d u s) (arr d u s).turns y - (arr d u s).port (arr d u s).chosen) = (arr d u s).chosen.sign*y := fun y => by
    rw [vv_off, ite_eq_right (lt_irrefl _)]
  have hnot : vv (arr d u s) (arr d u s).turns x ∉ Icc ((arr d u s).port .left) ((arr d u s).port .right) := fun hin => by
    have h1 := S0.inner_mem hin
    rw [← nmap_vv hO, hp] at h1
    have h2 := S0.trace_real (w := (p : ℂ)) h1 (by simp)
    have h2 : p = (arr d u s).x := by exact_mod_cast h2
    rw [nmap_vv hO, h2] at hp
    rcases (S0.corner _).1 hp with h3 | h3
    · have h4 := hv x
      have h5 := port_far (arr d u s)
      rw [h3] at h4
      cases hc : (arr d u s).chosen <;> rw [hc] at h4 h5 hs <;> simp only [Side.sign, Side.opp] at h4 h5
      · exact x0 (by linarith)
      · exact hfar .left (by simp only [Side.sign]; linarith)
    · have h4 := hv x
      have h5 := port_far (arr d u s)
      rw [h3] at h4
      cases hc : (arr d u s).chosen <;> rw [hc] at h4 h5 hs <;> simp only [Side.sign, Side.opp] at h4 h5
      · exact hfar .right (by simp only [Side.sign]; linarith)
      · exact x0 (by linarith)
  -- the real points near `x` are against the wall
  have hP : ∀ y, vv (arr d u s) (arr d u s).turns y ∉ Icc ((arr d u s).port .left) ((arr d u s).port .right) →
      nmap (arr d u s) (arr d u s).turns (realPt y) = realPt (hf (arr d u s).stem (vv (arr d u s) (arr d u s).turns y)).re := fun y hy => by
    rw [nmap_vv (hO' y), S0.f_real, (S0.out_real hy).2]; rfl
  have hpv : p = (hf (arr d u s).stem (vv (arr d u s) (arr d u s).turns x)).re := by
    have h1 := hP x hnot
    rw [hp] at h1
    exact Complex.ofReal_injective (OnePoint.coe_injective h1)
  have hcv := vv_cont hO
  have hre : ∀ v : ℝ, (value ((arr d u s).stem.hydroChart (realPt v))).re = (hf (arr d u s).stem v).re := fun v => by rw [S0.f_real]; rfl
  have hcp : ContinuousAt (fun y => y * (value ((arr d u s).stem.hydroChart (realPt (vv (arr d u s) (arr d u s).turns y)))).re) x :=
    continuousAt_id.mul (ContinuousAt.comp (g := fun v : ℝ => (value ((arr d u s).stem.hydroChart (realPt v))).re) (N62_7Fin.re_cont S0).continuousAt hcv)
  have hev : ∀ᶠ y in 𝓝 x, vv (arr d u s) (arr d u s).turns y ∉ Icc ((arr d u s).port .left) ((arr d u s).port .right) ∧
      0 < y * (value ((arr d u s).stem.hydroChart (realPt (vv (arr d u s) (arr d u s).turns y)))).re :=
    (hcv.eventually (isClosed_Icc.isOpen_compl.mem_nhds hnot)).and (hcp.eventually (lt_mem_nhds (by
      show 0 < x * (value ((arr d u s).stem.hydroChart (realPt (vv (arr d u s) (arr d u s).turns x)))).re
      rw [hre, ← hpv]; exact hxp)))
  have hcr : ContinuousAt (fun q => (value ((nrun (arr d u s) (arr d u s).turns).run q)).re) ρ := by
    refine Complex.continuous_re.continuousAt.comp (f := fun q => value ((nrun (arr d u s) (arr d u s).turns).run q)) ?_
    refine ContinuousAt.comp (g := value) ?_ (N17_2Window.continuous_run _).continuousAt
    rw [hx]; exact SphereRiemann.continuousAt_value _
  have hx' : (value ((nrun (arr d u s) (arr d u s).turns).run ρ)).re = x := by rw [hx]; exact Complex.ofReal_re x
  obtain ⟨ε, hε, hD⟩ := Metric.eventually_nhds_iff_ball.1 ((hcr.tendsto.eventually (by rw [hx']; exact hev)).and (Ioo_mem_nhds hρ.1 hρ.2))
  rw [Real.ball_eq_Ioo] at hD
  refine ⟨max r ((arr d u s).turns + 1 + (ρ - ε)), ⟨le_max_left _ _, max_lt hr (by linarith)⟩, fun q hq => ?_⟩
  have h1 := (le_max_right r ((arr d u s).turns + 1 + (ρ - ε))).trans_lt hq.1
  obtain ⟨q', rfl⟩ : ∃ q', q = (arr d u s).turns + 1 + q' := ⟨q - ((arr d u s).turns + 1), by ring⟩
  have h2 := hq.2
  obtain ⟨⟨h3, h4⟩, h5⟩ := hD q' ⟨by linarith, by linarith⟩
  rw [zr_cop _ _ ⟨h5.1, h5.2.le⟩]
  rcases N5_2Fin.closure_half_cases' (h.rep.run_cl le_rfl ⟨h5.1.le, h5.2.le⟩) with hin | hin | ⟨y, hy⟩
  · exact h.half_maps _ hin
  · exact absurd hin (by rw [← H.path]; exact H.good.finite q' ⟨h5.1.le, h5.2⟩)
  · exfalso
    have h6 : (value ((nrun (arr d u s) (arr d u s).turns).run q')).re = y := by rw [hy]; exact Complex.ofReal_re y
    rw [h6] at h3 h4
    rw [hre] at h4
    exact hno _ ⟨(le_max_left _ _).trans_lt hq.1, hq.2⟩ (.inr ⟨q', h5, rfl, y, _, hy, hP y h3, h4⟩)

end Hos

/-- **The step `ReturnStep`**, from the regular landing. -/
theorem returnStep_of (R25 : N43_2Fin.R25.Repaired25_6) : ReturnStep := by
  intro I u hu
  obtain ⟨S, hS⟩ := hos_host R25 I hu
  refine every_mono hS fun d _ H s => ?_
  have h := H s
  exact ⟨h.lan.hit, h.par, h.opens, fun t ht => h.stem_in ht, fun t _ hag r hr hno => h.before hag hr hno⟩

end IGBlueprint.Lib.N63_3Fin
