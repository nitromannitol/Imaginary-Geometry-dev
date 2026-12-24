import IGBlueprint.Lib.N78_MsmRec

/-!
# Node 78.1, `WorldStepJ`: the landing is the first contact

The theorems of `N78_MsmClk` and `N78_MsmRec` with the time of the landing: `RecAt` is `Rec` with its time `v`, `First`: `v` is the time of the seed line at its first point
off the image of the open half plane. (Texts and proofs of `image_time`, `exists_ld`, `Ld.record`, `exists_rec` with this addition.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Myv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Msm
open IGBlueprint.Lib.N62_2Fin (Wlk)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N28_2Fin (Fine IsPath Fol)
open IGBlueprint.Lib.N79_1FedWgt (Good late_secants late_clock lifts_int)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)
open IGBlueprint.Lib.N63_1Fin (Mvs clk_inv clk_cont clk_strict)

/-- `Rec` at the time `v`. -/
def RecAt (f : SphereMap) (L : ℂ → ℂ → ℝ) (Y : Passage) (y : ℝ) (j : ℤ) (v : ℝ) : Prop :=
  ∃ (b : Passage) (r₀ : ℝ), r₀ < 1 ∧ b.offset = 0 ∧ ContinuousOn b.pos (Icc r₀ 1) ∧ liftedSecants (Icc r₀ 1) b.pos b.arg ∧ b.pos 1 = y ∧
    (∀ r ∈ Ico r₀ 1, b.pos r ∈ H) ∧ (∀ r ∈ Ico r₀ 1, b.approach r 1 = j * fullTurn) ∧ Y.localArc v ∧ pt (Y.pos v) = f (pt (b.pos 1)) ∧
    ∀ u ∈ Ico r₀ 1, ∃ p ∈ Y.I, p < v ∧ (b.piece u 1).map f = Y.piece p v ∧ b.arg u 1 + L (b.pos u) (b.pos 1) = Y.arg p v

/-- The curve `L` is the path `x` with the clock `κ`; up to the time `T` it is in the image of the open half plane, and at `T` it is the image of `y`; `T` is the time `v` of `x`. -/
structure First (f : SphereMap) (y : ℝ) (L : Curve) (J : Set ℝ) (x : ℝ → ℂ) (v : ℝ) (κ : ℝ → ℝ) (T : ℝ) : Prop where
  mem : T ∈ Ioo (0:ℝ) 1
  time : κ T = v
  cont : ContinuousOn κ (Ioo 0 1)
  mono : StrictMonoOn κ (Ioo 0 1)
  run : ∀ r ∈ Ioo (0:ℝ) 1, κ r ∈ J ∧ L.run r = pt (x (κ r))
  early : ∀ w ∈ Ico (0:ℝ) T, L.run w ∈ f '' half
  hit : L.run T = f (realPt y)

section Clock
variable {z : ℂ} {γ : Ray} {c : Curve} {q : Sph}

/-- **The time of the image.** -/
theorem image_time0 {m s : Curve} {f : SphereMap} (hf : ContinuousOn f (closure half)) (hi : InjOn f (closure half)) (hm : m.trace ⊆ closure half)
    (hne : m.run 0 ≠ m.run 1) (h : (m.map f).Prefix s) :
    ∃ T : ℝ → ℝ, ContinuousOn T (Icc 0 1) ∧ StrictMonoOn T (Icc 0 1) ∧ MapsTo T (Icc 0 1) (Icc 0 1) ∧ T 0 = 0 ∧ ∀ r ∈ Icc (0:ℝ) 1, s.run (T r) = f (m.run r) := by
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ r ∈ Icc (0:ℝ) 1, m.run r ∈ closure half := fun r hr => hm ⟨r, hr, rfl⟩
  have hc : ContinuousOn (fun r => f (m.run r)) (Icc 0 1) := hf.comp (N17_2Window.continuous_run m).continuousOn hin
  obtain ⟨φ, k⟩ := clocked_fun hc
  have hM : Mvs fun r => f (m.run r) := fun a ha b hb hab => by
    obtain ⟨x, hx, h1⟩ := N53_1Fin.mvs_run z0 z1 hne a ha b hb hab
    exact ⟨x, hx, fun e => h1 (hi (hin x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩) (hin a ha) e)⟩
  have hrun : ∀ r ∈ Icc (0:ℝ) 1, (m.map f).run (φ r) = f (m.run r) := k.run
  have k00 : φ 0 = 0 := by
    obtain ⟨x, hx, e⟩ := k.surj z0
    exact le_antisymm (e ▸ k.mono z0 hx hx.1) (k.maps z0).1
  have k0 : (m.map f).run 0 = f (m.run 0) := by rw [← hrun 0 z0, k00]
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := N53_1Fin.pre_clk h ⟨φ 1, k.maps z1, fun e => hne (hi (hin 0 z0) (hin 1 z1) (by rw [← k0, ← e, hrun 1 z1]))⟩
  exact ⟨σ ∘ φ, s1.comp (clk_cont k) k.maps, s2.comp (clk_strict k hM) k.maps, s3.comp k.maps, by show σ (φ 0) = 0; rw [k00, s4], fun r hr => (s5 _ (k.maps hr)).trans (hrun r hr)⟩

end Clock

variable {k : ℝ} {bP bS : Steps} {u z : ℂ} {g h : HField} {f : SphereMap} {α : ℂ → ℝ} {L : ℂ → ℂ → ℝ} {y : ℝ} {q : Sph} {j : ℤ}

/-- **The late times of the ray of the pocket and of the seed ray.** -/
theorem exists_ldJ (hu : u ∈ H) (fP : Fine (around hWin u) (halfRay k 0 bP u g)) (fS : Fine (around hWin z) (halfRay k 0 bS z h))
    (wP : Wlk u (halfRay k 0 bP u g) (halfPath k 0 bP u g) (realPt y)) (wS : Wlk z (halfRay k 0 bS z h) (halfPath k 0 bS z h) q)
    (hpre : ((halfPath k 0 bP u g).map f).Prefix (halfPath k 0 bS z h)) (fc : ContinuousOn f (closure half)) (fi : InjOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w)) (hin : f (realPt y) ∈ half) (hj : (rayPa k bP u g).terminalIndex y j) :
    ∃ β τ ρ l d, Ld (rayPa k bP u g) (rayPa k bS z h) (localCoord f) y j β τ ρ l d ∧
      ∃ κ T, First f y (halfPath k 0 bS z h) (Alive (around hWin z) (halfRay k 0 bS z h)) (N43_1Fin.pos hWin z (halfRay k 0 bS z h)) (τ 1) κ T := by
  set F := localCoord f with hF
  set m := halfPath k 0 bP u g with hm
  set s := halfPath k 0 bS z h with hs
  set B := rayPa k bP u g with hB
  set Y := rayPa k bS z h with hY
  have hBI : B.I = Alive (around hWin u) (halfRay k 0 bP u g) := rfl
  have hYI : Y.I = Alive (around hWin z) (halfRay k 0 bS z h) := rfl
  have pB : IsPath B := Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) fP
  have pY : IsPath Y := Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) fS
  have eB : ∀ t ∈ B.I, B.pos t = N43_1Fin.pos hWin u (halfRay k 0 bP u g) t := fun t ht => fP.pos_eq ht
  have eY : ∀ t ∈ Y.I, Y.pos t = N43_1Fin.pos hWin z (halfRay k 0 bS z h) t := fun t ht => fS.pos_eq ht
  have mB : MapsTo B.pos B.I H := fun t ht => by rw [eB t ht]; exact (N43_2Fin.path_of_fine fP).maps ht
  have hyH : (y : ℂ) ∉ H := fun h => lt_irrefl (0:ℝ) (by have h' : 0 < (y : ℂ).im := h; rwa [Complex.ofReal_im] at h')
  have hHc : H ⊆ closure H := subset_closure
  have z0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the clocks
  obtain ⟨ρ, a1, a2, a3⟩ := ray_times wP
  obtain ⟨ρ', b1, b2, b3⟩ := ray_times wS
  have m0 : m.run 0 = pt u := wP.start
  have m1 : m.run 1 = realPt y := wP.finish
  have hmt : m.trace ⊆ closure half := by
    intro x hx
    rcases (wP.trace x).1 hx with h1 | h1 | ⟨t, ht, h1⟩
    · rw [h1]; exact N9_8.realPt_mem_closure_half y
    · rw [h1]; exact subset_closure ⟨u, hu, rfl⟩
    · rw [h1]; exact subset_closure ⟨_, (N43_2Fin.path_of_fine fP).maps ht, rfl⟩
  obtain ⟨T, c1, c2, c3, c0, c4⟩ := image_time0 fc fi hmt (by
    rw [m0, m1]; intro e; exact hyH (by rw [← show u = (y:ℂ) from OnePoint.coe_injective e]; exact hu)) hpre
  have hT1 : T 1 < 1 := by
    refine lt_of_le_of_ne (c3 z1).2 fun e => ?_
    have h1 := c4 1 z1
    rw [e, m1] at h1
    have h2 : s.run 1 = q := wS.finish
    rw [h2] at h1
    have h3 := wS.front
    rw [N17_2Far.isOpen_half.frontier_eq] at h3
    exact h3.2 (h1 ▸ hin)
  have hT : ∀ r ∈ Ioc (0:ℝ) 1, T r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    ⟨(c3 z0).1.trans_lt (c2 z0 ⟨hr.1.le, hr.2⟩ hr.1), (c2.monotoneOn ⟨hr.1.le, hr.2⟩ z1 hr.2).trans_lt hT1⟩
  set β : ℝ → ℂ := fun r => value (m.run r) with hβ
  set τ : ℝ → ℝ := ρ' ∘ T with hτ
  have hsub : Ioc (0:ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  have τc : ContinuousOn τ (Ioc 0 1) := b1.comp (c1.mono hsub) hT
  have τm : StrictMonoOn τ (Ioc 0 1) := fun x hx x' hx' hxx => b2 (hT x hx) (hT x' hx') (c2 (hsub hx) (hsub hx') hxx)
  have τI : ∀ r ∈ Ioc (0:ℝ) 1, τ r ∈ Y.I := fun r hr => (b3 _ (hT r hr)).1
  have βB : ∀ r ∈ Ioo (0:ℝ) 1, ρ r ∈ B.I ∧ β r = B.pos (ρ r) := fun r hr => by
    obtain ⟨h1, h2⟩ := a3 r hr
    refine ⟨h1, ?_⟩
    rw [eB _ h1]
    show value (m.run r) = _
    rw [h2, N79_1Cross.value_pt]
  have β1 : β 1 = y := by show value (m.run 1) = _; rw [m1]; exact N79_1Cross.value_pt _
  have βH : ∀ r ∈ Ioo (0:ℝ) 1, β r ∈ H := fun r hr => by rw [(βB r hr).2]; exact mB (βB r hr).1
  have βcl : ∀ r ∈ Ioc (0:ℝ) 1, β r ∈ closure H := fun r hr => by
    rcases hr.2.eq_or_lt with h1 | h1
    · rw [h1, β1]; exact N29_7Fin.ofReal_clH y
    · exact hHc (βH r ⟨hr.1, h1⟩)
  have βm : ∀ r ∈ Ioc (0:ℝ) 1, m.run r = pt (β r) := fun r hr => by
    rcases hr.2.eq_or_lt with h1 | h1
    · rw [h1, β1, m1]; rfl
    · rw [(a3 r ⟨hr.1, h1⟩).2]; show _ = pt (value (m.run r)); rw [(a3 r ⟨hr.1, h1⟩).2, N79_1Cross.value_pt]
  have βY : ∀ r ∈ Ioc (0:ℝ) 1, Y.pos (τ r) = F (β r) := fun r hr => by
    have h1 := c4 r (hsub hr)
    rw [(b3 _ (hT r hr)).2, βm r hr, ff _ (βcl r hr)] at h1
    rw [eY _ (τI r hr)]
    exact OnePoint.coe_injective h1
  have βc : ContinuousOn β (Ioc 0 1) := fun r hr => by
    have h1 : ContinuousAt value (m.run r) := by rw [βm r hr]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (h1.comp (N17_2Window.continuous_run m).continuousAt).continuousWithinAt
  -- the end
  have hhalf : ∀ {r : ℝ}, r ∈ Ico (1/2:ℝ) 1 → r ∈ Ioo (0:ℝ) 1 := fun {r} hr => ⟨by linarith [hr.1], hr.2⟩
  have hβl : Tendsto β (𝓝[<] 1) (𝓝 (y : ℂ)) := by
    rw [← β1]
    exact (βc 1 ⟨one_pos, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) Ioo_subset_Ioc_self))
  obtain ⟨k1, -, k3, k4⟩ := late_clock (O := H) (f := ρ) N25_6Fin.ordConnected_alive pB.cont mB hyH (show (1/2:ℝ) < 1 by norm_num) hβl
    (a2.mono fun r hr => hhalf hr) (a1.mono fun r hr => hhalf hr) fun r hr => βB r (hhalf hr)
  obtain ⟨a, ha, hBsec⟩ := late_secants (p := .flow k 0 0) (θ := 0) (j := 0) fP (fun e => hyH (by rw [e]; exact hu)) k3
  obtain ⟨r₁, hr₁, har⟩ := k1 a ha
  set v := τ 1 with hv
  have hvI : v ∈ Y.I := τI 1 ⟨one_pos, le_rfl⟩
  obtain ⟨d, hd, dI, dc, di, dsec⟩ := pY.arc v hvI
  -- a late interval on which everything is good
  have e1 : ∀ᶠ r in 𝓝[<] (1:ℝ), τ r ∈ Icc (v - d) (v + d) :=
    (((τc 1 ⟨one_pos, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) Ioo_subset_Ioc_self))).eventually
      (Icc_mem_nhds (by linarith) (by linarith)))
  obtain ⟨l, hl, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (e1.and ((k4.eventually hj.2).and (Ioo_mem_nhdsLT hr₁.2)))
  have hl : l < 1 := hl
  set r₂ := max l r₁ with hr₂
  have r2 : r₂ < 1 := max_lt hl hr₁.2
  have r20 : 0 < r₂ := (hhalf hr₁).1.trans_le (le_max_right _ _)
  have good : ∀ r ∈ Ioo r₂ 1, τ r ∈ Icc (v - d) (v + d) ∧ Tendsto (B.arg (ρ r)) (late B.I) (𝓝 (((y : ℂ) - B.pos (ρ r)).arg + j * fullTurn)) ∧ r ∈ Ioo r₁ 1 :=
    fun r hr => by
      obtain ⟨h1, h2, h3⟩ := hl' ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩
      exact ⟨h1, h2.2, h3⟩
  have sI : ∀ r ∈ Ioc r₂ 1, r ∈ Ioc (0:ℝ) 1 := fun r hr => ⟨r20.trans hr.1, hr.2⟩
  have sI' : ∀ r ∈ Ioo r₂ 1, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨r20.trans hr.1, hr.2⟩
  have sd : ∀ r ∈ Ioc r₂ 1, τ r ∈ Icc (v - d) (v + d) := fun r hr => by
    rcases hr.2.eq_or_lt with h1 | h1
    · rw [h1]; exact ⟨by linarith, by linarith⟩
    · exact (good r ⟨hr.1, h1⟩).1
  have sa : ∀ r ∈ Ioo r₂ 1, ρ r ∈ Alive (around hWin u) (halfRay k 0 bP u g) ∩ Ioi a := fun r hr =>
    ⟨(βB r (sI' r hr)).1, har.trans (a2 (hhalf hr₁) (sI' r hr) (good r hr).2.2.1)⟩
  have hX : First f y s (Alive (around hWin z) (halfRay k 0 bS z h)) (N43_1Fin.pos hWin z (halfRay k 0 bS z h)) (τ 1) ρ' (T 1) := by
    refine ⟨hT 1 ⟨one_pos, le_rfl⟩, rfl, b1, b2, b3, fun w hw => ?_, by rw [c4 1 z1, m1]⟩
    obtain ⟨r, hr, hr'⟩ := intermediate_value_Icc zero_le_one c1 (show w ∈ Icc (T 0) (T 1) from ⟨by rw [c0]; exact hw.1, hw.2.le⟩)
    have hr1 : r < 1 := lt_of_le_of_ne hr.2 fun e => hw.2.ne (by rw [← hr', e])
    rw [← hr', c4 r hr]
    rcases hr.1.eq_or_lt with h0 | h0
    · rw [← h0, m0]; exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · rw [(a3 r ⟨h0, hr1⟩).2]; exact ⟨_, ⟨_, (N43_2Fin.path_of_fine fP).maps (a3 r ⟨h0, hr1⟩).1, rfl⟩, rfl⟩
  refine ⟨β, τ, ρ, r₂, d, ⟨r2, hd, dI, dc, di, dsec, τc.mono sI, τm.mono sI, sd, a1.mono sI', a2.mono sI', fun r hr => βB r (sI' r hr), βc.mono sI, β1,
    fun r hr => βH r (sI' r hr), fun r hr => βY r (sI r hr), ?_, fun r hr => ?_⟩, _, _, hX⟩
  · have hm' : ∀ p ∈ secantDomain (Ioo r₂ 1), (ρ p.1, ρ p.2) ∈ secantDomain (Alive (around hWin u) (halfRay k 0 bP u g) ∩ Ioi a) := fun p hp =>
      ⟨sa _ hp.1, sa _ hp.2.1, a2 (sI' _ hp.1) (sI' _ hp.2.1) hp.2.2⟩
    have hc : ContinuousOn ρ (Ioo r₂ 1) := a1.mono sI'
    refine ⟨hBsec.1.comp (f := fun p : ℝ × ℝ => (ρ p.1, ρ p.2)) ((hc.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hc.comp continuousOn_snd fun p hp => hp.2.1)) hm', fun p hp => ?_⟩
    have h1 := hBsec.2 _ (hm' p hp)
    rw [(βB _ (sI' _ hp.1)).2, (βB _ (sI' _ hp.2.1)).2]; exact h1
  · have h1 := (good r hr).2.1.comp k4
    rwa [← (βB r (sI' r hr)).2] at h1

section Late
variable {B Y : Passage} {F : ℂ → ℂ} {β : ℝ → ℂ} {τ ρ : ℝ → ℝ} {l d : ℝ}

/-- **The record**, from the late times. -/
theorem recordAt (D : Ld B Y (localCoord f) y j β τ ρ l d) (hL : PairLift (closure H) (localCoord f) L) (fc : ContinuousOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w))
    (hn : ∀ r ∈ Ioo l 1, ∀ r' ∈ Ioo l 1, r < r' → B.arg (ρ r) (ρ r') + L (β r) (β r') = Y.arg (τ r) (τ r')) : RecAt f L Y y j (τ 1) := by
  have hl := D.lt
  have m1 : (1:ℝ) ∈ Ioc l 1 := ⟨hl, le_rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = (l + 1) / 2 := ⟨_, rfl⟩
  have r01 : r₀ < 1 := by linarith
  have r02 : l < r₀ := by linarith
  have hoo : Ioo l 1 ⊆ Ioc l 1 := Ioo_subset_Ioc_self
  have hIc : Icc r₀ 1 ⊆ Ioc l 1 := fun r hr => ⟨r02.trans_le hr.1, hr.2⟩
  have hIo : Ico r₀ 1 ⊆ Ioo l 1 := fun r hr => ⟨r02.trans_le hr.1, hr.2⟩
  have dIc : secantDomain (Icc r₀ 1) ⊆ secantDomain (Ioc l 1) := fun p hp => ⟨hIc hp.1, hIc hp.2.1, hp.2.2⟩
  have hd := D.pos
  let b : Passage := ⟨Icc r₀ 1, β, fun r r' => Y.arg (τ r) (τ r') - L (β r) (β r'), 0⟩
  have bsec : liftedSecants (Icc r₀ 1) b.pos b.arg := by
    refine ⟨(D.sec1.1.mono dIc).sub ((D.lc hL).mono dIc), fun p hp => ?_⟩
    have hp' := dIc hp
    have h1 : ArgOf (Y.arg (τ p.1) (τ p.2)) (localCoord f (β p.2) - localCoord f (β p.1)) := by
      rw [← D.βY _ hp'.1, ← D.βY _ hp'.2.1]; exact D.sec1.2 _ hp'
    have hne := D.ne hp'.1 hp'.2.1 hp'.2.2
    have h2 := (hL.2 _ (D.cl hp'.1) _ (D.cl hp'.2.1) hne).1
    have h3 := N27_3Fin.argOf_mul h1 (N29_13Fin.argOf_inv h2)
    show ArgOf (Y.arg (τ p.1) (τ p.2) - L (β p.1) (β p.2)) (β p.2 - β p.1)
    rw [sub_eq_add_neg]
    convert h3 using 1
    have h4 : localCoord f (β p.2) - localCoord f (β p.1) ≠ 0 := h1.1
    have h5 : β p.2 - β p.1 ≠ 0 := sub_ne_zero.2 hne.symm
    field_simp
  refine ⟨b, r₀, r01, rfl, D.βc.mono hIc, bsec, D.β1, fun r hr => D.βH r (hIo hr), fun r hr => ?_, ⟨d, hd, D.dI, D.dc, D.di, D.dsec⟩, ?_,
    fun w hw => ⟨τ w, D.dI (D.sd w (hoo (hIo hw))), D.τm (hoo (hIo hw)) m1 hw.2, ?_, ?_⟩⟩
  · -- the approach
    have hr' := hIo hr
    have l2 : Tendsto (fun r' => b.arg r r') (𝓝[<] 1) (𝓝 (b.arg r 1)) := by
      have h3 : ContinuousWithinAt (Function.uncurry b.arg) (secantDomain (Icc r₀ 1)) (r, 1) := bsec.1 (r, 1) ⟨⟨hr.1, hr.2.le⟩, ⟨r01.le, le_rfl⟩, hr.2⟩
      refine h3.tendsto.comp (f := fun y : ℝ => (r, y)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
      · filter_upwards [Ioo_mem_nhdsLT hr.2] with y hy
        exact ⟨⟨hr.1, hr.2.le⟩, ⟨hr.1.trans hy.1.le, hy.2.le⟩, hy.1⟩
    have l3 := tendsto_nhds_unique (l2.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hr'.2] with r' hr''
      have := hn r hr' r' ⟨hr'.1.trans hr''.1, hr''.2⟩ hr''.1
      show Y.arg (τ r) (τ r') - L (β r) (β r') = _
      linarith)) (D.late r hr')
    show b.arg r 1 - Flattening.halfArg .left (β 1 - β r) = _
    rw [l3, D.β1, half_dir (D.βH r hr')]; ring
  · show pt (Y.pos (τ 1)) = f (pt (β 1))
    rw [D.βY 1 m1, ff _ (D.cl m1)]
  · -- the piece
    have hwI : Icc w 1 ⊆ Ioc l 1 := fun r hr => hIc ⟨hw.1.trans hr.1, hr.2⟩
    have hin' : ∀ t ∈ Icc (0:ℝ) 1, w + (1 - w) * t ∈ Icc w 1 := fun t ht => ⟨by nlinarith [ht.1, hw.2], by nlinarith [ht.2, hw.2]⟩
    have hbc : ContinuousOn (fun t : ℝ => pt (β (w + (1 - w) * t))) (Icc 0 1) :=
      OnePoint.continuous_coe.comp_continuousOn ((D.βc.mono hwI).comp (by fun_prop) hin')
    have e3 : (b.piece w 1).map f = Curve.ofFun fun t => f (pt (β (w + (1 - w) * t))) := by
      refine N62_7Fin.map_ofFun hbc (fc.comp hbc fun t ht => ?_)
      exact N4_5.pt_mem_closure_half (N29_7Fin.mem_clH.1 (D.cl (hwI (hin' t ht))))
    have e4 : (Curve.ofFun fun t => f (pt (β (w + (1 - w) * t)))) = N28_2Fin.arc (fun r => Y.pos (τ r)) w 1 := by
      refine N1_2.ofFun_congr fun t ht => ?_
      have h1 := hwI (hin' t ht)
      show _ = pt (Y.pos (τ _))
      rw [D.βY _ h1, ff _ (D.cl h1)]
    have hτI : Icc (τ w) (τ 1) ⊆ Icc (τ 1 - d) (τ 1 + d) := Icc_subset_Icc (D.sd w (hoo (hIo hw))).1 (by linarith)
    rw [e3, e4]
    refine (N28_2Fin.arc_of_fol (β := Y.pos) hw.2 ?_ (D.dc.mono hτI) ⟨D.τc.mono hwI, D.τm.mono hwI, fun r _ => rfl⟩).trans rfl
    exact D.dc.comp (D.τc.mono hwI) fun r hr => D.sd r (hwI hr)
  · show Y.arg (τ w) (τ 1) - L (β w) (β 1) + L (β w) (β 1) = Y.arg (τ w) (τ 1)
    ring

end Late

/-- **The record.** -/
theorem exists_recJ (hk : flowing k) (hu : u ∈ H) (gP : Good k bP u g) (gS : Good k bS z h)
    (wP : Wlk u (halfRay k 0 bP u g) (halfPath k 0 bP u g) (realPt y)) (wS : Wlk z (halfRay k 0 bS z h) (halfPath k 0 bS z h) q)
    (hpre : ((halfPath k 0 bP u g).map f).Prefix (halfPath k 0 bS z h)) (fc : ContinuousOn f (closure half)) (fi : InjOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w)) (fd : DifferentiableOn ℂ (localCoord f) H) (fm : MapsTo (localCoord f) H H)
    (hα : ContinuousOn α H) (hL : PairLift (closure H) (localCoord f) L) (hdg : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (α w)))
    (hg : g = coordField hWin (localCoord f) α (chi k) h) (hin : f (realPt y) ∈ half) (hj : (rayPa k bP u g).terminalIndex y j) :
    ∃ v κ T, RecAt f L (rayPa k bS z h) y j v ∧
      First f y (halfPath k 0 bS z h) (Alive (around hWin z) (halfRay k 0 bS z h)) (N43_1Fin.pos hWin z (halfRay k 0 bS z h)) v κ T := by
  have oB : ∀ (b : Steps) (z : ℂ) (G : HField), (rayPa k b z G).offset = 0 := fun b z G => by
    show -0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = 0; push_cast; ring
  obtain ⟨β, τ, ρ, l, d, D, κ, T, hF⟩ := exists_ldJ hu gP.fine gS.fine wP wS hpre fc fi ff hin hj
  exact ⟨_, κ, T, recordAt D hL fc ff (D.turns (N43_1Fin.chi_pos hk) (oB _ _ _) (oB _ _ _) fd fm hα hL hdg hg gP.seat gS.seat), hF⟩

end IGBlueprint.Lib.N78_Myv
