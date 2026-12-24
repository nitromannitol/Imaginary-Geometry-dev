import IGBlueprint.Lib.N72_8FinWryMap

/-!
# Node 72.8, `LineRay`: rays of a disc and rays of the half-plane

`exists_list'`, `code_germ`: the versions of `Wry.exists_list`, `Wry.chart_germ` for a ray of any window `W` in place of a listed ray of the half-plane (the proofs are the same).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Drl

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Trk Conf Basis ChartOk Enum ratW ratW_basis pullW imW codeO Reads pos)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Phys)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N25_1Fin (Rg)
open Wry

variable {k θ : ℝ} {b₀ : Steps} {D V W : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {z : ℕ → ℂ}

/-- **The list of the chart**: the points of `z` in `V`, moved to `D`, and points of a dense list off `D`. -/
theorem exists_list' (C : Conf D V F G A) (hD : D ≤ W) (hV : V ≤ hWin) (hz : denseList hWin z) {e : ℕ → ℕ} (he : Enum z (points V) e) (hW : (points W).Nonempty) :
    ∃ d : ℕ → ℂ, denseList W d ∧ ∀ n, d n ∈ points D → ∃ m, d n = G (z (e m)) := by
  obtain ⟨y, hy⟩ := N43_1Fin.exists_dense W hW
  have hp := C.pull_dense hz hV he
  let d : ℕ → ℂ := fun n => if n % 2 = 0 then (if y (n / 2) ∈ points D then G (z (e 0)) else y (n / 2)) else G (z (e (n / 2)))
  have d1 : ∀ m, d (2 * m + 1) = G (z (e m)) := fun m => by
    show (if (2 * m + 1) % 2 = 0 then _ else _) = _
    rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
  have d0 : ∀ m, y m ∉ points D → d (2 * m) = y m := fun m hm => by
    show (if (2 * m) % 2 = 0 then _ else _) = _
    rw [ite_eq_left (by omega), show (2 * m) / 2 = m by omega, ite_eq_right hm]
  refine ⟨d, ⟨?_, fun x hx => mem_closure_iff.2 fun O hO hxO => ?_⟩, fun n hn => ?_⟩
  · rintro _ ⟨n, rfl⟩
    show (if n % 2 = 0 then _ else _) ∈ _
    split_ifs
    · exact hD (C.gmaps (he.mem 0))
    · exact hy.1 (mem_range_self _)
    · exact hD (C.gmaps (he.mem _))
  · by_cases h : ∃ y ∈ O, y ∈ points D
    · obtain ⟨y, hy, hyD⟩ := h
      obtain ⟨_, h1, ⟨m, rfl⟩⟩ := mem_closure_iff.1 (hp.2 hyD) O hO hy
      exact ⟨_, h1, 2 * m + 1, d1 m⟩
    · obtain ⟨_, h1, ⟨m, rfl⟩⟩ := mem_closure_iff.1 (hy.2 hx) O hO hxO
      exact ⟨_, h1, 2 * m, d0 m fun h2 => h ⟨_, h1, h2⟩⟩
  · by_cases h : n % 2 = 0
    · have e1 : d n = if y (n / 2) ∈ points D then G (z (e 0)) else y (n / 2) := ite_eq_left h
      by_cases h2 : y (n / 2) ∈ points D
      · exact ⟨0, by rw [e1, ite_eq_left h2]⟩
      · rw [e1, ite_eq_right h2] at hn; exact absurd hn h2
    · exact ⟨n / 2, ite_eq_right h⟩

theorem arc_of_fine (k θ : ℝ) {v : ℂ} {γ : Ray} (hf : N28_2Fin.Fine (around W v) γ) {t : ℝ} (ht : t ∈ Alive (around W v) γ) : N28_2Fin.LocArc (pos W v γ) t := by
  obtain ⟨d, hd, h1, h2, h3, -⟩ := (hf.isPath (p := .flow k 0 0) (θ := θ) (j := 0)).arc t ht
  exact ⟨d, hd, h2.congr fun r hr => (hf.pos_eq (h1 hr)).symm, h3.congr fun r hr => hf.pos_eq (h1 hr)⟩

/-- **The image of a ray of the window `W` which stays in the chart** runs along the ray of the image field, at each time (deterministic). -/
theorem code_germ (C : Conf D V F G A) (hV : V ≤ hWin) {γ : Ray} {g : Fld W} {h : HField} {e : ℕ → ℕ}
    (hch : ChartOk k (θ * (Seed.flow k 0 0).σ) D V F G z e (ratW (points hWin)) g h) {m : ℕ} (hm : z (e m) ∈ points V)
    (hf : N28_2Fin.Fine (around W (G (z (e m)))) γ) (hg : Rg (.flow k 0 0) (around W (G (z (e m)))) γ)
    (hr : ∀ l, G (z (e m)) ∈ points (pullW G (ratW (points hWin)) (points V) l).1 → Reads W (G (z (e m))) γ
      (pullW G (ratW (points hWin)) (points V) l).1 (codeO (.flow k 0 0) (G (z (e m))) (θ * (Seed.flow k 0 0).σ) (pullW G (ratW (points hWin)) (points V) l).1
        (pullW G (ratW (points hWin)) (points V) l).2 (restrictField (pullW G (ratW (points hWin)) (points V) l).2 g)))
    (hP : Phys k θ b₀ (z (e m)) h) {τ : ℝ} (hτ : τ ∈ Alive (around W (G (z (e m)))) γ) (hs : ∀ r ≤ τ, pos W (G (z (e m))) γ r ∈ points D) :
    ∃ σ ∈ Lv k θ b₀ (z (e m)) h, Germ (fun r => F (pos W (G (z (e m))) γ r)) (Xr k θ b₀ (z (e m)) h) τ σ := by
  set v := G (z (e m)) with hv
  set Y := pos W v γ with hY
  have hvD : v ∈ points D := C.gmaps hm
  have hFv : F v = z (e m) := C.inv.2 hm
  have hKD : insert v (Y '' Iic τ) ⊆ points D := insert_subset hvD (by rintro _ ⟨r, hr, rfl⟩; exact hs r hr)
  obtain ⟨k1, k2⟩ := N43_4Fin.trk_compact (N43_1Fin.trk_alive hg hτ)
  obtain ⟨l, l1, l2⟩ := (ratW_basis (points hWin)).ex (F '' insert v (Y '' Iic τ)) (points V) (k1.image_of_continuousOn (C.fd.continuousOn.mono hKD))
    (k2.image F (C.fd.continuousOn.mono hKD)) V.isOpen (by rintro _ ⟨y, hy, rfl⟩; exact C.bij.mapsTo (hKD hy)) hV
  have hzl : z (e m) ∈ points (ratW (points hWin) l).1 := l1 ⟨v, mem_insert _ _, hFv⟩
  have hins := ((ratW_basis (points hWin)).pair l).ins
  have s0 : closure (points (ratW (points hWin) l).1) ⊆ points V := hins.2.trans (subset_closure.trans l2)
  have hpt : points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1 = G '' points (ratW (points hWin) l).1 := by
    show points (imW G _) = _
    exact C.homeo.symm.points_imW (subset_closure.trans s0)
  obtain ⟨T, hT, t1, t2, y₀, ey₀⟩ := hr ⟨l, l2⟩ (by rw [hpt]; exact ⟨_, hzl, rfl⟩)
  have y : Trk Y v T := y₀
  have ey : _ = y.crv := ey₀
  have hτT : τ < T := N64_3Fin.late_code (X := Y) (v := v) (W := (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1)
    (by rw [hpt]; exact fun p hp => ⟨F p, l1 ⟨p, hp, rfl⟩, C.inv.1 (hKD hp)⟩) t2
  -- the ray is in the chart up to the time `T`
  have hTD : ∀ r ≤ T, Y r ∈ points D := fun r hr => by
    rcases hr.lt_or_eq with h1 | rfl
    · have h2 : Y r ∈ _ := t1 r h1
      rw [hpt] at h2
      obtain ⟨p, hp, hp'⟩ := h2
      rw [← hp']; exact C.gmaps (s0 (subset_closure hp))
    · have hcl : IsClosed (G '' closure (points (ratW (points hWin) l).1)) := (hins.1.image_of_continuousOn (C.gd.continuousOn.mono s0)).isClosed
      have h2 : Y r ∈ G '' closure (points (ratW (points hWin) l).1) := by
        have h3 : Tendsto Y (𝓝[<] r) (𝓝 (Y r)) := (y.cont r (mem_Iic.2 le_rfl)).mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)
        refine hcl.mem_of_tendsto h3 (eventually_nhdsWithin_of_forall fun q hq => ?_)
        have h4 : Y q ∈ _ := t1 q hq
        rw [hpt] at h4
        exact image_mono subset_closure h4
      obtain ⟨p, hp, hp'⟩ := h2
      rw [← hp']; exact C.gmaps (s0 hp)
  obtain ⟨y', ey'⟩ := trk_map y (F := F) (D := points D) D.isOpen C.fd.continuousOn (insert_subset hvD (by rintro _ ⟨r, hr, rfl⟩; exact hTD r hr))
  obtain ⟨T', hT', -, -, x, ex⟩ := hP.2 l hzl
  have e1 : y'.crv = x.crv := by
    rw [ey', ← ey, ← ex]; exact hch.eq m ⟨l, l2⟩ hzl
  have hM : Moves Y T := moves_of_arc fun t ht => arc_of_fine k θ hf (N28_2Fin.low_alive hT ht)
  obtain ⟨σ, hσ, hG⟩ := germ_of_crv y' x e1 (hM.map C.bij.injOn hTD) (moves_of_arc fun t ht => N43_2Fin.locArc_of_fine hP.1 t (lv_down hT' ht)) hτT
  exact ⟨σ, lv_down hT' hσ.le, hG⟩

end IGBlueprint.Lib.N72_8Fin.Drl
