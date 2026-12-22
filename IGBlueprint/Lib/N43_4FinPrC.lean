import IGBlueprint.Lib.N43_4FinSlt
import IGBlueprint.Lib.N43_4FinRay

/-!
# Node 43.4: a ray read in a chart

`Phys`: the codes of one ray in the original field. `chart_covers`: a ray which stays in the image of a chart is covered by the image of
the ray from the preimage of its seed in the field of the chart. `end_of_cover`: the end of the ray in the chart goes to the end of
the ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin

/-- The trace of a mapped curve. -/
theorem trace_map_image {f : ℂ → ℂ} {L : Set ℂ} (hL : IsCompact L) (hf : ContinuousOn (atInfinity f) (pt '' L)) {T : Curve}
    (hT : T.trace ⊆ pt '' L) : (T.map (atInfinity f)).trace ⊆ atInfinity f '' T.trace := by
  rw [N17_2Chart.map_eq (hL.image OnePoint.continuous_coe) hT hf, N19_2.trace_ofRaw]
  rintro _ ⟨u, rfl⟩
  exact ⟨_, N17_2Chart.rep_mem_trace T u, rfl⟩

/-- The run of a path up to a time is compact and connected. -/
theorem trk_compact {β : ℝ → ℂ} {z : ℂ} {T : ℝ} (h : Trk β z T) :
    IsCompact (insert z (β '' Iic T)) ∧ IsConnected (insert z (β '' Iic T)) := by
  have hi := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing
  have h1 : pt '' insert z (β '' Iic T) = range h.raw := by
    rw [← h.trace_crv, Trk.crv, N19_2.trace_ofRaw]
  refine ⟨hi.isCompact_iff.2 ?_, insert_nonempty _ _, hi.isPreconnected_image.1 ?_⟩
  · show IsCompact (pt '' _)
    rw [h1]; exact isCompact_range h.raw.continuous
  · show IsPreconnected (pt '' _)
    rw [h1]; exact isPreconnected_range h.raw.continuous

variable {k θ : ℝ} {b b₀ : Steps} {v : ℂ} {f : SphereMap} {α : ℂ → ℝ}

/-- The codes of the ray from `v` in the field `h`. -/
def Phys (k θ : ℝ) (b : Steps) (v : ℂ) (h : HField) : Prop :=
  N28_2Fin.Fine (around hWin v) (halfRay k θ b v h) ∧ ∀ l : RatIx (points hWin), v ∈ points (ratW (points hWin) l).1 →
    Reads hWin v (halfRay k θ b v h) (ratW (points hWin) l).1 (codeO (.flow k 0 0) v (θ * (Seed.flow k 0 0).σ)
      (ratW (points hWin) l).1 (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 h))

/-- The codes of a countable list of pairs of windows. -/
theorem ae_reads (hk : flowing k) (hb : b.valid) (hv : v ∈ H) {ι : Type} [Countable ι] {w : ι → Window × Window}
    (hw : ∀ i, Pair (points hWin) (w i)) :
    ∀ᵐ h ∂b.law, ∀ i, v ∈ points (w i).1 → Reads hWin v (halfRay k θ b v h) (w i).1 (codeO (.flow k 0 0) v
      (θ * (Seed.flow k 0 0).σ) (w i).1 (w i).2 (restrictField (w i).2 h)) := by
  refine ae_all_iff.2 fun i => ?_
  by_cases hi : v ∈ points (w i).1
  · have hp := hw i
    filter_upwards [code_sample (h := id) (N26_1Fin.flow_good k hk) (version_of frozen28_3 hk) (half_fits hb)
      (version (θ := θ) hk hb hv).2 hi hp.c1 hp.c2 hp.ins (hp.inside subset_rfl)] with h h1 _ using h1
  · exact ae_of_all _ fun _ h => absurd h hi

theorem ae_phys (hk : flowing k) (hb : b.valid) (hv : v ∈ H) : ∀ᵐ h ∂b.law, Phys k θ b v h := by
  filter_upwards [ae_fine_half (θ := θ) hk hb hv, ae_reads (θ := θ) hk hb hv (ratW_basis (points hWin)).pair] with h h1 h2
    using ⟨h1, h2⟩

/-- A live time is before the end of a level. -/
theorem trk_live {h : HField} (hf : N28_2Fin.Fine (around hWin v) (halfRay k θ b v h)) {t : ℝ} (ht : t ∈ Lv k θ b v h) :
    Trk (Xr k θ b v h) v t := by
  obtain ⟨n, hn⟩ := ht
  exact (trk_fine hf n).choose.mono hn

/-- **The ray is covered by the ray in the chart.** -/
theorem chart_covers (hk : flowing k) (hb : b.valid) (hu : IsUniformization f half (f '' half)) (hV : f '' half ⊆ half)
    (hL : Lift H (localCoord f) α) (hv : pt v ∈ f '' half) :
    ∃ u ∈ H, f (pt u) = pt v ∧ ∀ᵐ g ∂b.law, ∀ h : HField, g = coordField hWin (localCoord f) α (chi k) h → Phys k θ b₀ v h →
      (∀ t ∈ Lv k θ b₀ v h, pt (Xr k θ b₀ v h t) ∈ f '' half) → ∀ t ∈ Lv k θ b₀ v h, ∃ s : ℂ,
        (s = u ∨ ∃ r ∈ Lv k θ b u g, s = Xr k θ b u g r) ∧ f (pt s) = pt (Xr k θ b₀ v h t) := by
  obtain ⟨hf, V, hVU, C⟩ := cell_chart (U := hWin) hu hV hL
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have hw := ratW_basis (points hWin)
  have hVim : ∀ y : ℂ, pt y ∈ f '' half → y ∈ points V := by
    rintro y ⟨_, ⟨x, hx, rfl⟩, e⟩
    rw [hf x hx] at e
    rw [← OnePoint.coe_injective e]
    exact C.bij.mapsTo hx
  have hvV := hVim v hv
  set F := localCoord f
  set G := Function.invFunOn F (points hWin)
  have hu' : G v ∈ H := C.gmaps hvV
  have hHm : Harmonic (points hWin) b.mean := (N25_6Fin.mean_spec hb).1
  have f1 := ae_chart hk (version_of frozen28_3 hk) C hHG hHt hHc le_rfl hHm θ hw hVU (q := fun _ => v) (e := fun _ => 0)
  have f2 := ae_reads (θ := θ) (v := G v) hk hb hu' (C.pull_basis hw hVU).pair
  refine ⟨G v, hu', (hf _ hu').trans (congrArg pt (Function.invFunOn_eq (C.bij.surjOn hvV))), ?_⟩
  have f1' : ∀ᵐ g ∂b.law, _ := f1
  filter_upwards [f1', f2, ae_fine_half (θ := θ) hk hb hu'] with g g1 g2 g3 h hx ⟨p1, p2⟩ hin t ht
  have hch : ChartOk k (θ * (Seed.flow k 0 0).σ) hWin V F G (fun _ => v) (fun _ => 0) (ratW (points hWin)) g h :=
    g1 hWin h hVU fun O' _ hO' => by
      have hO'' : O' ≤ hWin := subset_closure.trans hO'
      rw [hx, ← N27_3Fin.pullAdd_self hO'']
      have q4 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := O') (f := F)
        (g := fun v => v) (a := fun v => -chi k * α v) (b := fun _ => 0) C.fd C.bij.injOn
        (fun v hv => hVU (C.bij.mapsTo hv)) (continuousOn_const.mul C.acont) differentiableOn_id (injOn_id _)
        (fun v hv => hO'' hv) continuousOn_const h
      exact q4.trans (N14_1.pullAdd_congrOn (fun v _ => rfl) (fun v _ => add_zero _) h)
  -- a window around the run up to `t`
  have hT := trk_live p1 ht
  obtain ⟨c1, c2⟩ := trk_compact hT
  have hKV : insert v (Xr k θ b₀ v h '' Iic t) ⊆ points V := by
    refine insert_subset hvV ?_
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨n, hn⟩ := ht
    exact hVim _ (hin s ⟨n, le_trans hs hn⟩)
  obtain ⟨l, l1, l2⟩ := hw.ex _ (points V) c1 c2 V.isOpen hKV hVU
  have hvl : v ∈ points (ratW (points hWin) l).1 := l1 (mem_insert _ _)
  obtain ⟨T, hT1, hT2, hT3, hT4, e1⟩ := p2 l hvl
  have htT : t < T := not_le.1 fun hh => hT3 (l1 (Or.inr ⟨T, hh, rfl⟩))
  have hmem : pt (Xr k θ b₀ v h t) ∈ (codeO (.flow k 0 0) v (θ * (Seed.flow k 0 0).σ) (ratW (points hWin) l).1
      (ratW (points hWin) l).2 (restrictField (ratW (points hWin) l).2 h)).trace := by
    rw [e1, Trk.trace_crv]
    exact ⟨_, Or.inr ⟨t, htT.le, rfl⟩, rfl⟩
  have hP := (C.pull_basis hw hVU).pair ⟨l, l2⟩
  have e2 := hch.eq 0 ⟨l, l2⟩ hvl
  have e3 := hch.tr 0 ⟨l, l2⟩ hvl
  rw [← e2] at hmem
  obtain ⟨p, hp, e4⟩ := trace_map_image hP.cpt ((contOn_atInfinity hWin.isOpen C.fd.continuousOn).mono (image_mono hP.sub)) e3 hmem
  have hul : G v ∈ points (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1 := by
    have s1 : points (ratW (points hWin) l).1 ⊆ points V :=
      (subset_closure.trans (hw.pair l).ins.2).trans (subset_closure.trans l2)
    show _ ∈ points (imW G _)
    rw [C.homeo.symm.points_imW s1]; exact ⟨_, hvl, rfl⟩
  obtain ⟨S, ⟨n, hS1⟩, -, -, hS4, e5⟩ := g2 ⟨l, l2⟩ hul
  have hp' : p ∈ (codeO (.flow k 0 0) (G v) (θ * (Seed.flow k 0 0).σ) (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).1
    (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).2 (restrictField (pullW G (ratW (points hWin)) (points V) ⟨l, l2⟩).2 g)).trace := hp
  rw [e5, Trk.trace_crv] at hp'
  obtain ⟨s, hs, rfl⟩ := hp'
  have hsH : s ∈ H := by
    rcases hs with rfl | ⟨r, hr, rfl⟩
    · exact hu'
    · exact (path_of_fine g3).maps ⟨n, le_trans hr hS1⟩
  refine ⟨s, ?_, (hf s hsH).trans e4⟩
  rcases hs with rfl | ⟨r, hr, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨r, ⟨n, le_trans hr hS1⟩, rfl⟩

/-- **The end of the ray in the chart.** -/
theorem end_of_cover {u : ℂ} {X : ℝ → ℂ} {L : Set ℝ} (hP : Path u X L) (hu : u ∈ H) (ht : ∀ t ∈ L, Trk X u t)
    (hd : ∀ t ∈ L, ∀ s ≤ t, s ∈ L) {q : Sph}
    (hq : q ∈ frontier half) (hlim : Tendsto (fun t => pt (X t)) (late L) (𝓝 q)) (hc : ContinuousOn f (closure half))
    (hm : MapsTo f half half) {Y : ℝ → Sph} {F : Filter ℝ} [F.NeBot] {p : Sph} (hY : Tendsto Y F (𝓝 p)) (hp : p ∉ half)
    (hcov : ∀ᶠ t in F, ∃ s : ℂ, (s = u ∨ ∃ r ∈ L, s = X r) ∧ f (pt s) = Y t) : f q = p := by
  by_contra hne
  obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := t2_separation hne
  have hqc : q ∈ closure half := frontier_subset_closure hq
  have h4 : ∀ᶠ y in 𝓝[closure half] q, f y ∈ A := (hc q hqc).eventually (hA.mem_nhds h1)
  have h5 : Tendsto (fun t => pt (X t)) (late L) (𝓝[closure half] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlim, (mem_late hP.ne).2 ?_⟩
    obtain ⟨a, ha⟩ := hP.ne
    exact ⟨a, ha, fun t ht => subset_closure ⟨_, hP.maps ht.1, rfl⟩⟩
  obtain ⟨a, ha, h6⟩ := (mem_late hP.ne).1 (h5.eventually h4)
  -- the first part is compact in the half-plane
  have hK := (trk_compact (ht a ha)).1
  have hKH : pt '' insert u (X '' Iic a) ⊆ half := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | ⟨r, hr, rfl⟩
    · exact ⟨_, hu, rfl⟩
    · exact ⟨_, hP.maps (hd a ha r hr), rfl⟩
  have hC : IsClosed (f '' (pt '' insert u (X '' Iic a))) :=
    ((hK.image OnePoint.continuous_coe).image_of_continuousOn (hc.mono (hKH.trans subset_closure))).isClosed
  have hpC : p ∉ f '' (pt '' insert u (X '' Iic a)) := by
    rintro ⟨x, hx, rfl⟩
    exact hp (hm (hKH hx))
  obtain ⟨t, ⟨s, hs, e⟩, t1, t2⟩ := (hcov.and ((hY.eventually (hB.mem_nhds h2)).and
    (hY.eventually (hC.isOpen_compl.mem_nhds hpC)))).exists
  rw [← e] at t1 t2
  rcases hs with rfl | ⟨r, hr, rfl⟩
  · exact t2 ⟨_, ⟨_, mem_insert _ _, rfl⟩, rfl⟩
  · rcases le_or_gt r a with h7 | h7
    · exact t2 ⟨_, ⟨_, Or.inr ⟨r, h7, rfl⟩, rfl⟩, rfl⟩
    · exact Set.disjoint_left.1 h3 (h6 ⟨hr, h7⟩) t1

end IGBlueprint.Lib.N43_4Fin
