import IGBlueprint.Lib.N78_MziTrn

/-!
# Node 78.1, `WorldStepC joinedH`: a landing on the wall, from the pocket to the half plane

`land_move`: the ray (any angle `θ`) of the field of a chart `f` lands at the real point `y` with the terminal index `j`; `f` maps `y` to the real point `x`, and is real and
increasing near `y`. Then the ray of the whole field, which goes along the image, lands at `x` with the same index. The two rays have the same turns, since both have the flow
line heights (`N79_1RulCal.off_eq`), and the chart adds no turn near `y` (`turn_small`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzi

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_2Fin (Wlk)
open IGBlueprint.Lib.N25_6Fin (Alive posAt)
open IGBlueprint.Lib.N28_2Fin (Fine IsPath)
open IGBlueprint.Lib.N62_8Fin (Banked Carries)
open IGBlueprint.Lib.N66_1Fin (reoff Sided Seat)
open IGBlueprint.Lib.N79_1FedWgt (late_secants late_clock lifts_int)
open IGBlueprint.Lib.N78_Msm (ray_times image_time)

/-- The ray of angle `θ` from `z` as a passage. -/
def rayAt (k θ : ℝ) (b : Steps) (z : ℂ) (G : HField) : Passage := Passage.ray hWin z (halfRay k θ b z G) k θ

/-- What is used of the field: the ray is regular and has its heights. -/
structure Gd (k θ : ℝ) (b : Steps) (z : ℂ) (G : HField) : Prop where
  fine : Fine (around hWin z) (halfRay k θ b z G)
  seat : ∀ s ∈ (rayAt k θ b z G).I, Seat k G (rayAt k θ b z G) s

theorem ae_gd {k : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid) {z : ℂ} (hz : z ∈ H) (θ : ℝ) : ∀ᵐ G ∂b.law, Gd k θ b z G := by
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right N43_1Fin.half_greenian.2.1
  have hS : SameField (.proper hWin b.mean) k b.law (fun _ : Unit => z) (fun _ => θ) id fun h _ => halfRay k θ b z h :=
    ⟨hk, N43_1Fin.half_fits hb, N43_2Fin.isProb_law hk hb, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun _ => (N43_2Fin.version hk hb hz).2⟩
  filter_upwards [N66_1Fin.ray_seat hS] with G g using ⟨(g ()).1, (g ()).2⟩

variable {k θ : ℝ} {bP bS : Steps} {u z : ℂ} {g h : HField} {f : SphereMap} {α : ℂ → ℝ} {L : ℂ → ℂ → ℝ} {y x : ℝ} {q : Sph} {j : ℤ}

/-- A landing ray has a terminal index. -/
theorem exists_index {γ : Ray} (hF : Fine (around hWin z) γ) (hz : z ∈ H)
    (hx : Tendsto (Passage.ray hWin z γ k θ).pos (late (Passage.ray hWin z γ k θ).I) (𝓝 (x : ℂ))) : ∃ j : ℤ, (Passage.ray hWin z γ k θ).terminalIndex x j := by
  have hL := hF.logArc 0
  have hne : (Passage.ray hWin z γ k θ).I.Nonempty := ⟨_, N25_6Fin.endTime_alive 0⟩
  refine N27_1.LiveSecants.exists_terminalIndex_project (b := Passage.logLine (around hWin z) γ (.flow k 0 0) θ 0) (z := z) hL.op hne hL.low hL.cont hL.inj hL.far rfl
    (mem_of_superset (N25_6Fin.late_mem hne.some_mem) fun t ht => ?_) (fun h0 => ?_) hx
  · have e : (Passage.ray hWin z γ k θ).pos t = _ := hF.pos_eq ht.1
    show (Passage.ray hWin z γ k θ).pos t ∈ H
    rw [e]; exact (N43_2Fin.path_of_fine hF).maps ht.1
  · have := congrArg Complex.im h0
    rw [Complex.ofReal_im] at this
    exact (ne_of_gt (show 0 < z.im from hz)) this.symm

/-- The late times of the ray `B` of the chart and of the ray `Y` of the whole field. -/
structure Ct (B Y : Passage) (F : ℂ → ℂ) (y : ℝ) (x : ℝ) (β : ℝ → ℂ) (τ ρ : ℝ → ℝ) (l : ℝ) : Prop where
  lt : l < 1
  βB : ∀ r ∈ Ioo l 1, ρ r ∈ B.I ∧ β r = B.pos (ρ r)
  βY : ∀ r ∈ Ioo l 1, τ r ∈ Y.I ∧ Y.pos (τ r) = F (β r)
  ρm : StrictMonoOn ρ (Ioo l 1)
  ρc : ContinuousOn ρ (Ioo l 1)
  τm : StrictMonoOn τ (Ioo l 1)
  τc : ContinuousOn τ (Ioo l 1)
  βc : ContinuousOn β (Ioo l 1)
  βl : Tendsto β (𝓝[<] 1) (𝓝 (y : ℂ))
  βH : ∀ r ∈ Ioo l 1, β r ∈ H
  ρl : Tendsto ρ (𝓝[<] 1) (late B.I)
  τl : Tendsto τ (𝓝[<] 1) (late Y.I)
  Bs : liftedSecants (Ioo l 1) β fun r r' => B.arg (ρ r) (ρ r')
  Ys : liftedSecants (Ioo l 1) (fun r => Y.pos (τ r)) fun r r' => Y.arg (τ r) (τ r')

/-- Secants along a clock. -/
theorem sec_clock {A : Passage} {γ : ℝ → ℂ} {t : ℝ → ℝ} {l : ℝ} {J : Set ℝ} (h : liftedSecants J A.pos A.arg) (hJ : MapsTo t (Ioo l 1) J)
    (hm : StrictMonoOn t (Ioo l 1)) (hc : ContinuousOn t (Ioo l 1)) (he : ∀ r ∈ Ioo l 1, γ r = A.pos (t r)) :
    liftedSecants (Ioo l 1) γ fun r r' => A.arg (t r) (t r') := by
  have hm' : ∀ p ∈ secantDomain (Ioo l 1), (t p.1, t p.2) ∈ secantDomain J := fun p hp => ⟨hJ hp.1, hJ hp.2.1, hm hp.1 hp.2.1 hp.2.2⟩
  refine ⟨h.1.comp (f := fun p : ℝ × ℝ => (t p.1, t p.2)) ((hc.comp continuousOn_fst fun p hp => hp.1).prodMk
      (hc.comp continuousOn_snd fun p hp => hp.2.1)) hm', fun p hp => ?_⟩
  have h1 := h.2 _ (hm' p hp)
  rw [he _ hp.1, he _ hp.2.1]; exact h1

/-- **The late times**, and the landing. -/
theorem exists_ct (hu : u ∈ H) (hz : z ∈ H) (gP : Gd k θ bP u g) (gS : Gd k θ bS z h)
    (wP : Wlk u (halfRay k θ bP u g) (halfPath k θ bP u g) (realPt y)) (wS : Wlk z (halfRay k θ bS z h) (halfPath k θ bS z h) q)
    (hpre : ((halfPath k θ bP u g).map f).Prefix (halfPath k θ bS z h)) (fc : ContinuousOn f (closure half)) (fi : InjOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w)) (fcc : ContinuousOn (localCoord f) (closure H)) 
    (hx : f (realPt y) = realPt x) :
    Ray.lands hWin z (halfRay k θ bS z h) (realPt x) ∧ Tendsto (rayAt k θ bS z h).pos (late (rayAt k θ bS z h).I) (𝓝 (x : ℂ)) ∧
      ∃ β τ ρ l, Ct (rayAt k θ bP u g) (rayAt k θ bS z h) (localCoord f) y x β τ ρ l := by
  set F := localCoord f with hF
  set m := halfPath k θ bP u g with hm
  set s := halfPath k θ bS z h with hs
  set B := rayAt k θ bP u g with hB
  set Y := rayAt k θ bS z h with hY
  have fP := gP.fine
  have fS := gS.fine
  have hBI : B.I = Alive (around hWin u) (halfRay k θ bP u g) := rfl
  have hYI : Y.I = Alive (around hWin z) (halfRay k θ bS z h) := rfl
  have pB : IsPath B := Fine.isPath (p := .flow k 0 0) (θ := θ) (j := 0) fP
  have pY : IsPath Y := Fine.isPath (p := .flow k 0 0) (θ := θ) (j := 0) fS
  have eB : ∀ t ∈ B.I, B.pos t = N43_1Fin.pos hWin u (halfRay k θ bP u g) t := fun t ht => fP.pos_eq ht
  have eY : ∀ t ∈ Y.I, Y.pos t = N43_1Fin.pos hWin z (halfRay k θ bS z h) t := fun t ht => fS.pos_eq ht
  have mB : MapsTo B.pos B.I H := fun t ht => by rw [eB t ht]; exact (N43_2Fin.path_of_fine fP).maps ht
  have mY : MapsTo Y.pos Y.I H := fun t ht => by rw [eY t ht]; exact (N43_2Fin.path_of_fine fS).maps ht
  have hreal : ∀ t : ℝ, (t : ℂ) ∉ H := fun t h => lt_irrefl (0:ℝ) (by have h' : 0 < (t : ℂ).im := h; rwa [Complex.ofReal_im] at h')
  have hHc : H ⊆ closure H := subset_closure
  have hyc : (y : ℂ) ∈ closure H := N29_7Fin.ofReal_clH y
  have hFy : F y = x := OnePoint.coe_injective ((ff _ hyc).symm.trans hx)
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
  obtain ⟨T, c1, c2, c3, c4⟩ := image_time fc fi hmt (by
    rw [m0, m1]; intro e; exact hreal y (by rw [← show u = (y:ℂ) from OnePoint.coe_injective e]; exact hu)) hpre
  have hT : ∀ r ∈ Ioo (0:ℝ) 1, T r ∈ Ioo (0:ℝ) 1 := fun r hr =>
    ⟨(c3 z0).1.trans_lt (c2 z0 ⟨hr.1.le, hr.2.le⟩ hr.1), (c2 ⟨hr.1.le, hr.2.le⟩ z1 hr.2).trans_le (c3 z1).2⟩
  set β : ℝ → ℂ := fun r => value (m.run r) with hβ
  set τ : ℝ → ℝ := ρ' ∘ T with hτ
  have hsub : Ioo (0:ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  have τc : ContinuousOn τ (Ioo 0 1) := b1.comp (c1.mono hsub) hT
  have τm : StrictMonoOn τ (Ioo 0 1) := fun x hx x' hx' hxx => b2 (hT x hx) (hT x' hx') (c2 (hsub hx) (hsub hx') hxx)
  have τI : ∀ r ∈ Ioo (0:ℝ) 1, τ r ∈ Y.I := fun r hr => (b3 _ (hT r hr)).1
  have βB : ∀ r ∈ Ioo (0:ℝ) 1, ρ r ∈ B.I ∧ β r = B.pos (ρ r) := fun r hr => by
    obtain ⟨h1, h2⟩ := a3 r hr
    refine ⟨h1, ?_⟩
    rw [eB _ h1]
    show value (m.run r) = _
    rw [h2, N79_1Cross.value_pt]
  have β1 : β 1 = y := by show value (m.run 1) = _; rw [m1]; exact N79_1Cross.value_pt _
  have βH : ∀ r ∈ Ioo (0:ℝ) 1, β r ∈ H := fun r hr => by rw [(βB r hr).2]; exact mB (βB r hr).1
  have βm : ∀ r ∈ Ioo (0:ℝ) 1, m.run r = pt (β r) := fun r hr => by
    show _ = pt (value (m.run r)); rw [(a3 r hr).2, N79_1Cross.value_pt]
  have βY : ∀ r ∈ Ioo (0:ℝ) 1, Y.pos (τ r) = F (β r) := fun r hr => by
    have h1 := c4 r (hsub hr)
    rw [(b3 _ (hT r hr)).2, βm r hr, ff _ (hHc (βH r hr))] at h1
    rw [eY _ (τI r hr)]
    exact OnePoint.coe_injective h1
  have βl : Tendsto β (𝓝[<] 1) (𝓝 (y : ℂ)) := by
    rw [← β1]
    have h1 : ContinuousAt value (m.run 1) := by rw [m1]; exact N4_5.continuousAt_value (OnePoint.coe_ne_infty _)
    exact ((h1.comp (N17_2Window.continuous_run m).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have βc : ContinuousOn β (Ioo 0 1) := fun r hr => by
    have h1 : ContinuousAt value (m.run r) := by rw [βm r hr]; exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact (h1.comp (N17_2Window.continuous_run m).continuousAt).continuousWithinAt
  have hhalf : ∀ {r : ℝ}, r ∈ Ico (1/2:ℝ) 1 → r ∈ Ioo (0:ℝ) 1 := fun {r} hr => ⟨by linarith [hr.1], hr.2⟩
  have βlH : Tendsto β (𝓝[<] 1) (𝓝[H] (y : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨βl, by filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr using βH r hr⟩
  have Fl : Tendsto (fun r => F (β r)) (𝓝[<] 1) (𝓝 (x : ℂ)) := by
    rw [← hFy]
    exact (fcc _ hyc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨βl, by filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr using hHc (βH r hr)⟩)
  obtain ⟨k1, -, k3, k4⟩ := late_clock (O := H) (f := ρ) N25_6Fin.ordConnected_alive pB.cont mB (hreal y) (show (1/2:ℝ) < 1 by norm_num) βl
    (a2.mono fun r hr => hhalf hr) (a1.mono fun r hr => hhalf hr) fun r hr => βB r (hhalf hr)
  obtain ⟨n1, -, n3, n4⟩ := late_clock (O := H) (f := τ) N25_6Fin.ordConnected_alive pY.cont mY (hreal x) (show (1/2:ℝ) < 1 by norm_num) Fl
    (τm.mono fun r hr => hhalf hr) (τc.mono fun r hr => hhalf hr) fun r hr => ⟨τI r (hhalf hr), (βY r (hhalf hr)).symm⟩
  -- the landing
  have hland : Ray.lands hWin z (halfRay k θ bS z h) (realPt x) := by
    refine N25_6Fin.lands_of_tendsto ?_
    refine ((OnePoint.continuous_coe.tendsto _).comp n3).congr' ?_
    filter_upwards [N25_6Fin.late_mem (τI (1/2) ⟨by norm_num, by norm_num⟩)] with t ht
    exact congrArg pt (fS.pos_eq ht.1)
  -- the secants
  obtain ⟨a, ha, hBsec⟩ := late_secants (p := .flow k 0 0) (θ := θ) (j := 0) fP (fun e => hreal y (by rw [e]; exact hu)) k3
  obtain ⟨a', ha', hYsec⟩ := late_secants (p := .flow k 0 0) (θ := θ) (j := 0) fS (fun e => hreal x (by rw [e]; exact hz)) n3
  obtain ⟨r₁, hr₁, har⟩ := k1 a ha
  obtain ⟨r₂, hr₂, har'⟩ := n1 a' ha'
  set l := max r₁ r₂ with hl
  have hl1 : l < 1 := max_lt hr₁.2 hr₂.2
  have l0 : 0 < l := (hhalf hr₁).1.trans_le (le_max_left _ _)
  have sI : ∀ r ∈ Ioo l 1, r ∈ Ioo (0:ℝ) 1 := fun r hr => ⟨l0.trans hr.1, hr.2⟩
  have sa : ∀ r ∈ Ioo l 1, ρ r ∈ Alive (around hWin u) (halfRay k θ bP u g) ∩ Ioi a := fun r hr =>
    ⟨(βB r (sI r hr)).1, har.trans (a2 (hhalf hr₁) (sI r hr) ((le_max_left _ _).trans_lt hr.1))⟩
  have sa' : ∀ r ∈ Ioo l 1, τ r ∈ Alive (around hWin z) (halfRay k θ bS z h) ∩ Ioi a' := fun r hr =>
    ⟨τI r (sI r hr), har'.trans (τm (hhalf hr₂) (sI r hr) ((le_max_right _ _).trans_lt hr.1))⟩
  exact ⟨hland, n3, β, τ, ρ, l, hl1, fun r hr => βB r (sI r hr), fun r hr => ⟨τI r (sI r hr), βY r (sI r hr)⟩, a2.mono sI, a1.mono sI, τm.mono sI, τc.mono sI, βc.mono sI, βl,
    fun r hr => βH r (sI r hr), k4, n4, sec_clock (A := B) hBsec sa (a2.mono sI) (a1.mono sI) fun r hr => (βB r (sI r hr)).2,
    sec_clock (A := Y) hYsec sa' (τm.mono sI) (τc.mono sI) fun _ _ => rfl⟩

section Ct
variable {B Y : Passage} {F : ℂ → ℂ} {β : ℝ → ℂ} {τ ρ : ℝ → ℝ} {l : ℝ}

theorem Ct.ne (D : Ct B Y F y x β τ ρ l) {r r' : ℝ} (hr : r ∈ Ioo l 1) (hr' : r' ∈ Ioo l 1) (h : r < r') : β r ≠ β r' := fun e =>
  (D.Bs.2 (r, r') ⟨hr, hr', h⟩).1 (sub_eq_zero.2 e.symm)

theorem Ct.sec (D : Ct B Y F y x β τ ρ l) (hL : PairLift (closure H) F L) :
    liftedSecants (Ioo l 1) (fun r => Y.pos (τ r)) fun r r' => B.arg (ρ r) (ρ r') + L (β r) (β r') := by
  have cl : ∀ r ∈ Ioo l 1, β r ∈ closure H := fun r hr => subset_closure (D.βH r hr)
  have Lc : ContinuousOn (fun p : ℝ × ℝ => L (β p.1) (β p.2)) (secantDomain (Ioo l 1)) :=
    hL.1.comp (f := fun p : ℝ × ℝ => (β p.1, β p.2)) ((D.βc.comp continuousOn_fst fun _ hp => hp.1).prodMk
      (D.βc.comp continuousOn_snd fun _ hp => hp.2.1)) fun p hp => ⟨cl _ hp.1, cl _ hp.2.1, D.ne hp.1 hp.2.1 hp.2.2⟩
  refine ⟨D.Bs.1.add Lc, fun p hp => ?_⟩
  have h3 := N27_3Fin.pairLift_add hL (cl _ hp.1) (cl _ hp.2.1) (D.Bs.2 p hp)
  show ArgOf _ (Y.pos (τ p.2) - Y.pos (τ p.1))
  rw [(D.βY _ hp.1).2, (D.βY _ hp.2.1).2]; exact h3

/-- **The turns of the two rays agree**, since both have the flow line heights. -/
theorem Ct.turns (D : Ct B Y F y x β τ ρ l) (hχ : 0 < chi k) (oBY : B.offset = Y.offset) (mY : MapsTo Y.pos Y.I H) (fd : DifferentiableOn ℂ F H) (fm : MapsTo F H H)
    (hα : ContinuousOn α H) (hL : PairLift (closure H) F L) (hdg : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (α w)))
    (hg : g = coordField hWin F α (chi k) h) (gP : ∀ s ∈ B.I, Seat k g B s) (gS : ∀ s ∈ Y.I, Seat k h Y s) :
    ∀ r ∈ Ioo l 1, ∀ r' ∈ Ioo l 1, r < r' → B.arg (ρ r) (ρ r') + L (β r) (β r') = Y.arg (τ r) (τ r') := by
  have hl1 := D.lt
  obtain ⟨n, hn⟩ := lifts_int hl1 D.Ys (D.sec hL)
  suffices hn0 : n = 0 by
    intro r hr r' hr' h
    have := hn r hr r' hr' h
    rwa [hn0, Int.cast_zero, zero_mul, add_zero] at this
  set r := (l + 1) / 2 with hr
  have hrI : r ∈ Ioo l 1 := ⟨by linarith, by linarith⟩
  have hN' : Ioo l 1 ∈ 𝓝 r := Ioo_mem_nhds hrI.1 hrI.2
  set X : Passage := ⟨Ioo l 1, fun r => Y.pos (τ r), fun r r' => Y.arg (τ r) (τ r'), 0⟩ with hX
  have C1 : Carries k 0 (points hWin) F L (reoff X (Y.offset + chi k * (n * fullTurn))) B (Ioo l 1) ρ := by
    refine ⟨fun _ h => h, fun t ht => (D.βB t ht).1, D.ρm, D.ρc, fun t ht => ?_, fun t ht t' ht' h => ?_⟩
    · rw [← (D.βB t ht).2]; exact ⟨D.βH t ht, (D.βY t ht).2.symm⟩
    · show Y.offset + chi k * (n * fullTurn) + 0 + chi k * Y.arg (τ t) (τ t') = B.offset + chi k * (B.arg (ρ t) (ρ t') + L (B.pos (ρ t)) (B.pos (ρ t')))
      rw [← (D.βB t ht).2, ← (D.βB t' ht').2, hn t ht t' ht' h, oBY]; ring
  have C2 : ∀ W : Window, (∀ t ∈ Ioo l 1, Y.pos (τ t) ∈ points W) → Carries k 0 (points W) id (fun _ _ => 0) (reoff X Y.offset) Y (Ioo l 1) τ := fun W hW =>
    ⟨fun _ h => h, fun t ht => (D.βY t ht).1, D.τm, D.τc, fun t ht => ⟨hW t ht, rfl⟩, fun t ht t' ht' h => by
      show Y.offset + 0 + chi k * Y.arg (τ t) (τ t') = Y.offset + chi k * (Y.arg (τ t) (τ t') + 0)
      ring⟩
  have hxH : ∀ t ∈ Ioo l 1, Y.pos (τ t) ∈ points hWin := fun t ht => mY (D.βY t ht).1
  have sB := (gP (ρ r) (D.βB r hrI).1).self_of_nhds
  have sY := (gS (τ r) (D.βY r hrI).1).self_of_nhds
  have hLo : PairLift (points hWin) F L := N27_3Fin.pairLift_mono hL subset_closure
  have h1 : Banked k h (reoff X (Y.offset + chi k * (n * fullTurn))) r := by
    refine N62_8Fin.banked_carry (V := hWin) (W := hWin) (O := hWin) (h' := g) le_rfl fd ?_ fm hα hLo hdg ?_ C1 hN' rfl sB.1
    · intro w hw w' hw' e
      by_contra hne
      have h2 := (hLo.2 w hw w' hw' hne).1.1
      exact h2 (by rw [e, sub_self, zero_div])
    · rw [N21_2.restrictField_self, N25_2Pin.shift_zero]; exact hg
  have h2 := N79_1RulCal.banked_ride (O := hWin) (W := hWin) (U := hWin) (g := h) (h := h) le_rfl le_rfl (by rw [N25_2Pin.shift_zero]) (C2 hWin hxH) hN' sY.1
  have h3 := N79_1RulCal.sided_ride (C2 ⊤ fun _ _ => trivial) hN' (sY.2.up (subset_univ _))
  have e := N79_1RulCal.off_eq (W := hWin) le_rfl le_rfl rfl (c := reoff X Y.offset) (hxH r hrI) h1 h2 h3
  have hft : fullTurn ≠ 0 := Real.two_pi_pos.ne'
  have h4 : (n : ℝ) = 0 := ((mul_eq_zero.1 ((mul_eq_zero.1 (by linarith : chi k * (n * fullTurn) = 0)).resolve_left hχ.ne')).resolve_right hft)
  exact_mod_cast h4
/-- **The two indices agree.** -/
theorem Ct.index (D : Ct B Y F y x β τ ρ l) (hL : PairLift (closure H) F L) (hs : ∀ᶠ z in 𝓝[H] (y : ℂ), |L z y| ≤ π / 2)
    (hn : ∀ r ∈ Ioo l 1, ∀ r' ∈ Ioo l 1, r < r' → B.arg (ρ r) (ρ r') + L (β r) (β r') = Y.arg (τ r) (τ r')) {J : ℤ}
    (hj : B.terminalIndex y j) (hJ : Y.terminalIndex x J) : J = j := by
  have hl1 := D.lt
  have hHc : H ⊆ closure H := subset_closure
  have hyc : (y : ℂ) ∈ closure H := N29_7Fin.ofReal_clH y
  have hreal : ∀ t : ℝ, (t : ℂ) ∉ H := fun t h => lt_irrefl (0:ℝ) (by have h' : 0 < (t : ℂ).im := h; rwa [Complex.ofReal_im] at h')
  have βlH : Tendsto β (𝓝[<] 1) (𝓝[H] (y : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨D.βl, by filter_upwards [Ioo_mem_nhdsLT hl1] with r hr using D.βH r hr⟩
  obtain ⟨r, ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, hr⟩ := (((D.ρl.eventually hj.2).and ((D.τl.eventually hJ.2).and (βlH.eventually hs))).and
    (Ioo_mem_nhdsLT hl1)).exists
  have l1 : Tendsto (fun r' => B.arg (ρ r) (ρ r')) (𝓝[<] 1) (𝓝 (((y : ℂ) - B.pos (ρ r)).arg + j * fullTurn)) := h2.comp D.ρl
  have l2 : Tendsto (fun r' => Y.arg (τ r) (τ r')) (𝓝[<] 1) (𝓝 (((x : ℂ) - Y.pos (τ r)).arg + J * fullTurn)) := h4.comp D.τl
  have hry : β r ≠ y := fun e => hreal y (e ▸ D.βH r hr)
  have l3 : Tendsto (fun r' => L (β r) (β r')) (𝓝[<] 1) (𝓝 (L (β r) y)) := by
    have h6 : ContinuousWithinAt (Function.uncurry L) {q : ℂ × ℂ | q.1 ∈ closure H ∧ q.2 ∈ closure H ∧ q.1 ≠ q.2} (β r, (y : ℂ)) :=
      hL.1 (β r, (y : ℂ)) ⟨hHc (D.βH r hr), hyc, hry⟩
    refine h6.tendsto.comp (f := fun r' : ℝ => (β r, β r')) (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds D.βl, ?_⟩)
    filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr'
    have h7 : r' ∈ Ioo l 1 := ⟨hr.1.trans hr'.1, hr'.2⟩
    exact ⟨hHc (D.βH r hr), hHc (D.βH r' h7), D.ne hr h7 hr'.1⟩
  have e := tendsto_nhds_unique (l2.congr' (by
    filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr'
    have := hn r hr r' ⟨hr.1.trans hr'.1, hr'.2⟩ hr'.1
    exact this.symm)) (l1.add l3)
  have im : ∀ {w : ℂ} (t : ℝ), w ∈ H → ((t : ℂ) - w).arg ∈ Ioo (-π) 0 := fun {w} t hw => by
    have h4 : ((t : ℂ) - w).im < 0 := by
      have h5 : 0 < w.im := hw
      rw [Complex.sub_im, Complex.ofReal_im]; linarith
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.2 h4⟩
  have i1 := im y h1
  have i2 := im x h3
  have h5' := abs_le.1 h5
  have hpi := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  rw [hft] at e
  have b1' : ((J : ℝ) - j) * π < 1 * π := by nlinarith [i1.1, i1.2, i2.1, i2.2, h5'.1, h5'.2]
  have b2' : (-1 : ℝ) * π < ((J : ℝ) - j) * π := by nlinarith [i1.1, i1.2, i2.1, i2.2, h5'.1, h5'.2]
  have d1 := lt_of_mul_lt_mul_right b1' hpi.le
  have d2 := lt_of_mul_lt_mul_right b2' hpi.le
  have d3 : J - j < 1 := by exact_mod_cast d1
  have d4 : -1 < J - j := by exact_mod_cast d2
  omega

end Ct

/-- **A landing on the wall is carried by a chart.** -/
theorem land_move (hk : flowing k) (hu : u ∈ H) (hz : z ∈ H) (gP : Gd k θ bP u g) (gS : Gd k θ bS z h)
    (wP : Wlk u (halfRay k θ bP u g) (halfPath k θ bP u g) (realPt y)) (wS : Wlk z (halfRay k θ bS z h) (halfPath k θ bS z h) q)
    (hpre : ((halfPath k θ bP u g).map f).Prefix (halfPath k θ bS z h)) (fc : ContinuousOn f (closure half)) (fi : InjOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w)) (fcc : ContinuousOn (localCoord f) (closure H)) (fd : DifferentiableOn ℂ (localCoord f) H)
    (fm : MapsTo (localCoord f) H H) (hα : Lift H (localCoord f) α) (hL : PairLift (closure H) (localCoord f) L)
    (hdg : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (α w))) (h0 : Tendsto α (𝓝[H] (y : ℂ)) (𝓝 0))
    (hg : g = coordField hWin (localCoord f) α (chi k) h) (hx : f (realPt y) = realPt x) (hj : (rayAt k θ bP u g).terminalIndex y j) :
    Ray.lands hWin z (halfRay k θ bS z h) (realPt x) ∧ (rayAt k θ bS z h).terminalIndex x j := by
  obtain ⟨h1, h2, β, τ, ρ, l, D⟩ := exists_ct (k := k) (θ := θ) hu hz gP gS wP wS hpre fc fi ff fcc hx
  refine ⟨h1, ?_⟩
  obtain ⟨J, hJ⟩ := exists_index (k := k) (θ := θ) gS.fine hz h2
  have mY : MapsTo (rayAt k θ bS z h).pos (rayAt k θ bS z h).I H := fun t ht => by
    rw [show (rayAt k θ bS z h).pos t = _ from gS.fine.pos_eq ht]; exact (N43_2Fin.path_of_fine gS.fine).maps ht
  have hn := D.turns (N43_1Fin.chi_pos hk) rfl mY fd fm hα.1 hL hdg hg gP.seat gS.seat
  have e := D.index hL (turn_small fd hα hL hdg h0) hn hj hJ
  rw [← e]; exact hJ

end IGBlueprint.Lib.N78_Mzi
