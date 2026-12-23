import IGBlueprint.Lib.N72_8FinWryCrv
import IGBlueprint.Lib.N65_4FinT2
import IGBlueprint.Lib.N65_4FinRay
import IGBlueprint.Lib.N65_4FinIStp

/-!
# Node 72.8, `WallRay`: a listed ray in a fixed chart is a listed ray

`rayMap`: a chart `F : D → V` between windows of the half-plane is fixed before the field `g` is drawn. Almost surely, for ALL fields `h` which are `g` in the chart: at each time at
which the ray of `g` from `u` is in `D`, its image runs along a ray of `h` from a point of a given dense list. The list may depend on the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Trk Conf Basis ChartOk Enum ratW ratW_basis pullW imW codeO half_greenian)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N43_4Fin (Phys trk_live trk_compact ae_reads)
open IGBlueprint.Lib.N28_4Fin (Germ)

variable {k θ : ℝ} {b b₀ : Steps} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {u : ℂ} {z : ℕ → ℂ}

theorem lv_down {v : ℂ} {h : HField} {t s : ℝ} (ht : t ∈ Lv k θ b v h) (hs : s ≤ t) : s ∈ Lv k θ b v h := by
  obtain ⟨n, hn⟩ := ht; exact ⟨n, hs.trans hn⟩

/-- **Nearby rays of a list**: at each time a ray of a dense list is joined by a ray of the list which starts close to this point and stays there. (`RayGood.short` for all steps.) -/
theorem ae_near (hk : flowing k) (hb : b.valid) (hz : denseList hWin z) (θ : ℝ) :
    ∀ᵐ g ∂b.law, ∀ i, ∀ τ ∈ Lv k θ b (z i) g, ∀ O ∈ 𝓝 (Xr k θ b (z i) g τ),
      ∃ j, z j ∈ O ∧ ∃ τ' ∈ Lv k θ b (z j) g, (∀ r ≤ τ', Xr k θ b (z j) g r ∈ O) ∧ Germ (Xr k θ b (z i) g) (Xr k θ b (z j) g) τ τ' := by
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have h4 := ae_all_iff.2 fun j => N27_5Fin.ae_confined (N27_5Closed.shortHelpers hk) (N65_4Fin.ordinary_half hk hb hzH θ) hz j
  filter_upwards [ae_all_iff.2 fun i => N43_2Fin.ae_fine_half (θ := θ) hk hb (hzH i), ae_all_iff.2 fun i => N43_2Fin.ae_escape (θ := θ) N31_2Fin.n31_2 hk hb (hzH i), h4,
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => N59_1Fin.half_keep hk hb θ (hzH i) (hzH j)] with g h1 h2 h3 h5 i τ hτ O hO
  exact N65_4Fin.short_of h1 h5 h2 h3 i hτ hO

/-- **The list of the chart**: the points of `z` in `V`, moved to `D`, and the points of `z` off `D`. -/
theorem exists_list (C : Conf D V F G A) (hD : D ≤ hWin) (hV : V ≤ hWin) (hz : denseList hWin z) {e : ℕ → ℕ} (he : Enum z (points V) e) :
    ∃ d : ℕ → ℂ, denseList hWin d ∧ ∀ n, d n ∈ points D → ∃ m, d n = G (z (e m)) := by
  have hp := C.pull_dense hz hV he
  let d : ℕ → ℂ := fun n => if n % 2 = 0 then (if z (n / 2) ∈ points D then G (z (e 0)) else z (n / 2)) else G (z (e (n / 2)))
  have d1 : ∀ m, d (2 * m + 1) = G (z (e m)) := fun m => by
    show (if (2 * m + 1) % 2 = 0 then _ else _) = _
    rw [ite_eq_right (by omega), show (2 * m + 1) / 2 = m by omega]
  have d0 : ∀ m, z m ∉ points D → d (2 * m) = z m := fun m hm => by
    show (if (2 * m) % 2 = 0 then _ else _) = _
    rw [ite_eq_left (by omega), show (2 * m) / 2 = m by omega, ite_eq_right hm]
  refine ⟨d, ⟨?_, fun x hx => mem_closure_iff.2 fun O hO hxO => ?_⟩, fun n hn => ?_⟩
  · rintro _ ⟨n, rfl⟩
    show (if n % 2 = 0 then _ else _) ∈ _
    split_ifs
    · exact hD (C.gmaps (he.mem 0))
    · exact hz.1 (mem_range_self _)
    · exact hD (C.gmaps (he.mem _))
  · by_cases h : ∃ y ∈ O, y ∈ points D
    · obtain ⟨y, hy, hyD⟩ := h
      obtain ⟨_, h1, ⟨m, rfl⟩⟩ := mem_closure_iff.1 (hp.2 hyD) O hO hy
      exact ⟨_, h1, 2 * m + 1, d1 m⟩
    · obtain ⟨_, h1, ⟨m, rfl⟩⟩ := mem_closure_iff.1 (hz.2 hx) O hO hxO
      exact ⟨_, h1, 2 * m, d0 m fun h2 => h ⟨_, h1, h2⟩⟩
  · by_cases h : n % 2 = 0
    · have e1 : d n = if z (n / 2) ∈ points D then G (z (e 0)) else z (n / 2) := ite_eq_left h
      by_cases h2 : z (n / 2) ∈ points D
      · exact ⟨0, by rw [e1, ite_eq_left h2]⟩
      · rw [e1, ite_eq_right h2] at hn; exact absurd hn h2
    · exact ⟨n / 2, ite_eq_right h⟩

/-- **The image of a ray which stays in the chart** runs along the ray of the image field, at each time (deterministic). -/
theorem chart_germ (C : Conf D V F G A) (hV : V ≤ hWin) {g h : HField} {e : ℕ → ℕ}
    (hch : ChartOk k (θ * (Seed.flow k 0 0).σ) D V F G z e (ratW (points hWin)) g h) {m : ℕ} (hm : z (e m) ∈ points V)
    (hf : N28_2Fin.Fine (around hWin (G (z (e m)))) (halfRay k θ b (G (z (e m))) g))
    (hr : ∀ l, G (z (e m)) ∈ points (pullW G (ratW (points hWin)) (points V) l).1 → N43_1Fin.Reads hWin (G (z (e m))) (halfRay k θ b (G (z (e m))) g)
      (pullW G (ratW (points hWin)) (points V) l).1 (codeO (.flow k 0 0) (G (z (e m))) (θ * (Seed.flow k 0 0).σ) (pullW G (ratW (points hWin)) (points V) l).1
        (pullW G (ratW (points hWin)) (points V) l).2 (restrictField (pullW G (ratW (points hWin)) (points V) l).2 g)))
    (hP : Phys k θ b₀ (z (e m)) h) {τ : ℝ} (hτ : τ ∈ Lv k θ b (G (z (e m))) g) (hs : ∀ r ≤ τ, Xr k θ b (G (z (e m))) g r ∈ points D) :
    ∃ σ ∈ Lv k θ b₀ (z (e m)) h, Germ (fun r => F (Xr k θ b (G (z (e m))) g r)) (Xr k θ b₀ (z (e m)) h) τ σ := by
  set v := G (z (e m)) with hv
  set Y := Xr k θ b v g with hY
  have hvD : v ∈ points D := C.gmaps hm
  have hFv : F v = z (e m) := C.inv.2 hm
  have hKD : insert v (Y '' Iic τ) ⊆ points D := insert_subset hvD (by rintro _ ⟨r, hr, rfl⟩; exact hs r hr)
  obtain ⟨k1, k2⟩ := trk_compact (trk_live hf hτ)
  obtain ⟨l, l1, l2⟩ := (ratW_basis (points hWin)).ex (F '' insert v (Y '' Iic τ)) (points V) (k1.image_of_continuousOn (C.fd.continuousOn.mono hKD))
    (k2.image F (C.fd.continuousOn.mono hKD)) V.isOpen (by rintro _ ⟨y, hy, rfl⟩; exact C.bij.mapsTo (hKD hy)) hV
  have hzl : z (e m) ∈ points (ratW (points hWin) l).1 := l1 ⟨v, mem_insert _ _, hFv⟩
  have hins := ((ratW_basis (points hWin)).pair l).ins
  have s0 : closure (points (ratW (points hWin) l).1) ⊆ points V := hins.2.trans (subset_closure.trans l2)
  have hpt : points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1 = G '' points (ratW (points hWin) l).1 := by
    show points (imW G _) = _
    exact C.homeo.symm.points_imW (subset_closure.trans s0)
  obtain ⟨T, hT, t1, t2, y, ey⟩ := hr ⟨l, l2⟩ (by rw [hpt]; exact ⟨_, hzl, rfl⟩)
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
        have h3 : Tendsto Y (𝓝[<] r) (𝓝 (Y r)) := (((N43_2Fin.path_of_fine hf).cont.continuousAt ((N43_2Fin.path_of_fine hf).op.mem_nhds hT)).tendsto).mono_left nhdsWithin_le_nhds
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
  have hM : Moves Y T := moves_of_arc fun t ht => N43_2Fin.locArc_of_fine hf t (lv_down hT ht)
  obtain ⟨σ, hσ, hG⟩ := germ_of_crv y' x e1 (hM.map C.bij.injOn hTD) (moves_of_arc fun t ht => N43_2Fin.locArc_of_fine hP.1 t (lv_down hT' ht)) hτT
  exact ⟨σ, lv_down hT' hσ.le, hG⟩

/-- **A listed ray in a fixed chart is a listed ray.** -/
theorem rayMap (hk : flowing k) (hb : b.valid) (θ : ℝ) (C : Conf D V F G A) (hD : D ≤ hWin) (hV : V ≤ hWin) (hu : u ∈ H) (hz : denseList hWin z) :
    ∀ᵐ g ∂b.law, ∀ (b₀ : Steps) (h : HField), restrictField D g = coordField D F A (chi k) h → (∀ i, Phys k θ b₀ (z i) h) →
      ∀ τ ∈ Lv k θ b u g, Xr k θ b u g τ ∈ points D → ∃ i, ∃ σ ∈ Lv k θ b₀ (z i) h, Germ (fun r => F (Xr k θ b u g r)) (Xr k θ b₀ (z i) h) τ σ := by
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hne : (points V).Nonempty := by
    obtain ⟨φ, -, hφ⟩ := C.sc2
    exact ⟨_, hφ.mapsTo (show (0 : ℂ) ∈ _ from Metric.mem_ball_self one_pos)⟩
  obtain ⟨en, hen⟩ := N43_1Fin.exists_enum_dense hz hV hne
  obtain ⟨d, hd, hdG⟩ := exists_list C hD hV hz hen
  have hw := ratW_basis (points hWin)
  have hz' : denseList hWin fun n => Nat.casesOn n u d := by
    refine ⟨?_, hd.2.trans (closure_mono ?_)⟩
    · rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact hu
      | succ n => exact hd.1 (mem_range_self n)
    · rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩
  have hGH : ∀ m, G (z (en m)) ∈ H := fun m => hD (C.gmaps (hen.mem m))
  have f1 := N43_1Fin.ae_chart hk (N47_2Fin.Pie.planeVersion hk) C hHG hHt hHc hD (N25_6Fin.mean_spec hb).1 θ hw hV (q := z) (e := en)
  have f1' : ∀ᵐ g ∂b.law, _ := f1
  have f2 := ae_all_iff.2 fun m => ae_reads (θ := θ) hk hb (hGH m) fun i => ((C.pull_basis hw hV).pair i).mono (((C.pull_basis hw hV).pair i).sub.trans hD)
  filter_upwards [f1', f2, ae_near hk hb hz' θ, ae_all_iff.2 fun m => N43_2Fin.ae_fine_half (θ := θ) hk hb (hGH m), N43_2Fin.ae_fine_half (θ := θ) hk hb hu]
    with g g1 g_ g2 g3 g4 b₀ h hx hP τ hτ hτD
  have hne0 : Xr k θ b u g τ ≠ u := fun h0 => g4.ne_zero hτ (add_eq_right.1 h0)
  obtain ⟨j, hj, τ', hτ', h1, h2⟩ := g2 0 τ hτ (points D ∩ {u}ᶜ) (Filter.inter_mem (D.isOpen.mem_nhds hτD) (isOpen_compl_singleton.mem_nhds hne0))
  cases j with
  | zero => exact absurd rfl hj.2
  | succ n =>
    obtain ⟨m, hm⟩ := hdG n hj.1
    change τ' ∈ Lv k θ b (d n) g at hτ'
    change ∀ r ≤ τ', Xr k θ b (d n) g r ∈ _ at h1
    change Germ (Xr k θ b u g) (Xr k θ b (d n) g) τ τ' at h2
    rw [hm] at hτ' h1 h2
    have hch : ChartOk k (θ * (Seed.flow k 0 0).σ) D V F G z en (ratW (points hWin)) g h := g1 hWin h hV fun O' _ hO' => by
      have hO'' : O' ≤ D := subset_closure.trans hO'
      rw [← N28_2Fin.restrict_restrict hO'' hD, hx]
      exact N27_5FinHR.restrict_pull hO'' C.fd C.bij.injOn (fun z hz => hV (C.bij.mapsTo hz)) (continuousOn_const.mul C.acont) _
    obtain ⟨σ, hσ, hG⟩ := chart_germ C hV hch (hen.mem m) (g3 m) (g_ m) (hP (en m)) hτ' fun r hr => (h1 r hr).1
    exact ⟨en m, σ, hσ, (N65_4Fin.germ_map h2 F).trans hG⟩

end IGBlueprint.Lib.N72_8Fin.Wry
