import IGBlueprint.Lib.N78_MsmClk
import IGBlueprint.Lib.N79_1FedWgtLnd
import IGBlueprint.Lib.N63_2FinGap
import IGBlueprint.Lib.N29_13FinOch
import IGBlueprint.Lib.N62_7FinCrv

/-!
# Node 78.1, `success_merged`, `ArcStep`: the ray of the pocket as a record on the seed ray

`Rec`: the end of the ray of the pocket is a record at the real point `y` with the approach `j` turns, and its image under the chart is a piece of the seed ray, with
the turns which the chart prescribes. `exists_rec`: this holds if the ray of the pocket lands at `y` with the terminal index `j` and `y` is mapped into the half plane. The
number of turns between the two rays is `0`, since both have the flow line heights (`N79_1RulCal.off_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Msm

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_2Fin (Wlk)
open IGBlueprint.Lib.N25_6Fin (Alive)
open IGBlueprint.Lib.N28_2Fin (Fine IsPath Fol)
open IGBlueprint.Lib.N62_8Fin (Banked Carries)
open IGBlueprint.Lib.N66_1Fin (reoff Sided Seat)
open IGBlueprint.Lib.N79_1FedWgt (Good late_secants late_clock lifts_int)

/-- The ray from `z` as a passage. -/
def rayPa (k : ℝ) (b : Steps) (z : ℂ) (G : HField) : Passage := Passage.ray hWin z (halfRay k 0 b z G) k 0

/-- **The end of a ray as a record on another passage.** -/
def Rec (f : SphereMap) (L : ℂ → ℂ → ℝ) (Y : Passage) (y : ℝ) (j : ℤ) : Prop :=
  ∃ (b : Passage) (r₀ v : ℝ), r₀ < 1 ∧ b.offset = 0 ∧ ContinuousOn b.pos (Icc r₀ 1) ∧ liftedSecants (Icc r₀ 1) b.pos b.arg ∧ b.pos 1 = y ∧
    (∀ r ∈ Ico r₀ 1, b.pos r ∈ H) ∧ (∀ r ∈ Ico r₀ 1, b.approach r 1 = j * fullTurn) ∧ Y.localArc v ∧ pt (Y.pos v) = f (pt (b.pos 1)) ∧
    ∀ u ∈ Ico r₀ 1, ∃ p ∈ Y.I, p < v ∧ (b.piece u 1).map f = Y.piece p v ∧ b.arg u 1 + L (b.pos u) (b.pos 1) = Y.arg p v

/-- The approach of a point of the half plane. -/
theorem half_dir {y : ℝ} {p : ℂ} (hp : p ∈ H) : Flattening.halfArg .left ((y : ℂ) - p) = ((y : ℂ) - p).arg := by
  have h1 : ((y : ℂ) - p).im < 0 := by
    have : 0 < p.im := hp
    rw [Complex.sub_im, Complex.ofReal_im]; linarith
  show -(star ((y : ℂ) - p)).arg = _
  rw [Complex.star_def, Complex.arg_conj, ite_eq_right (fun h => ?_), neg_neg]
  have h2 := Complex.arg_eq_pi_iff.1 h
  rw [h2.2] at h1; exact lt_irrefl _ h1

variable {k : ℝ} {bP bS : Steps} {u z : ℂ} {g h : HField} {f : SphereMap} {α : ℂ → ℝ} {L : ℂ → ℂ → ℝ} {y : ℝ} {q : Sph} {j : ℤ}

/-- The late times: `β` is the end of the ray `B` with the clock `ρ`, its image runs along `Y` with the clock `τ`. -/
structure Ld (B Y : Passage) (F : ℂ → ℂ) (y : ℝ) (j : ℤ) (β : ℝ → ℂ) (τ ρ : ℝ → ℝ) (l d : ℝ) : Prop where
  lt : l < 1
  pos : 0 < d
  dI : Icc (τ 1 - d) (τ 1 + d) ⊆ Y.I
  dc : ContinuousOn Y.pos (Icc (τ 1 - d) (τ 1 + d))
  di : InjOn Y.pos (Icc (τ 1 - d) (τ 1 + d))
  dsec : liftedSecants (Icc (τ 1 - d) (τ 1 + d)) Y.pos Y.arg
  τc : ContinuousOn τ (Ioc l 1)
  τm : StrictMonoOn τ (Ioc l 1)
  sd : ∀ r ∈ Ioc l 1, τ r ∈ Icc (τ 1 - d) (τ 1 + d)
  ρc : ContinuousOn ρ (Ioo l 1)
  ρm : StrictMonoOn ρ (Ioo l 1)
  ρI : ∀ r ∈ Ioo l 1, ρ r ∈ B.I ∧ β r = B.pos (ρ r)
  βc : ContinuousOn β (Ioc l 1)
  β1 : β 1 = y
  βH : ∀ r ∈ Ioo l 1, β r ∈ H
  βY : ∀ r ∈ Ioc l 1, Y.pos (τ r) = F (β r)
  sec : liftedSecants (Ioo l 1) β fun r r' => B.arg (ρ r) (ρ r')
  late : ∀ r ∈ Ioo l 1, Tendsto (fun r' => B.arg (ρ r) (ρ r')) (𝓝[<] 1) (𝓝 (((y : ℂ) - β r).arg + j * fullTurn))

/-- **The late times of the ray of the pocket and of the seed ray.** -/
theorem exists_ld (hu : u ∈ H) (fP : Fine (around hWin u) (halfRay k 0 bP u g)) (fS : Fine (around hWin z) (halfRay k 0 bS z h))
    (wP : Wlk u (halfRay k 0 bP u g) (halfPath k 0 bP u g) (realPt y)) (wS : Wlk z (halfRay k 0 bS z h) (halfPath k 0 bS z h) q)
    (hpre : ((halfPath k 0 bP u g).map f).Prefix (halfPath k 0 bS z h)) (fc : ContinuousOn f (closure half)) (fi : InjOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w)) (hin : f (realPt y) ∈ half) (hj : (rayPa k bP u g).terminalIndex y j) :
    ∃ β τ ρ l d, Ld (rayPa k bP u g) (rayPa k bS z h) (localCoord f) y j β τ ρ l d := by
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
  obtain ⟨T, c1, c2, c3, c4⟩ := image_time fc fi hmt (by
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
  refine ⟨β, τ, ρ, r₂, d, r2, hd, dI, dc, di, dsec, τc.mono sI, τm.mono sI, sd, a1.mono sI', a2.mono sI', fun r hr => βB r (sI' r hr), βc.mono sI, β1,
    fun r hr => βH r (sI' r hr), fun r hr => βY r (sI r hr), ?_, fun r hr => ?_⟩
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

theorem Ld.cl (D : Ld B Y F y j β τ ρ l d) {r : ℝ} (hr : r ∈ Ioc l 1) : β r ∈ closure H := by
  rcases hr.2.eq_or_lt with h1 | h1
  · rw [h1, D.β1]; exact N29_7Fin.ofReal_clH y
  · exact subset_closure (D.βH r ⟨hr.1, h1⟩)

theorem Ld.ne (D : Ld B Y F y j β τ ρ l d) {r r' : ℝ} (hr : r ∈ Ioc l 1) (hr' : r' ∈ Ioc l 1) (h : r < r') : β r ≠ β r' := fun e =>
  (D.τm hr hr' h).ne (D.di (D.sd r hr) (D.sd r' hr') (by rw [D.βY r hr, D.βY r' hr', e]))

theorem Ld.sec1 (D : Ld B Y F y j β τ ρ l d) : liftedSecants (Ioc l 1) (fun r => Y.pos (τ r)) fun r r' => Y.arg (τ r) (τ r') := by
  have hm' : ∀ p ∈ secantDomain (Ioc l 1), (τ p.1, τ p.2) ∈ secantDomain (Icc (τ 1 - d) (τ 1 + d)) := fun p hp =>
    ⟨D.sd _ hp.1, D.sd _ hp.2.1, D.τm hp.1 hp.2.1 hp.2.2⟩
  exact ⟨D.dsec.1.comp (f := fun p : ℝ × ℝ => (τ p.1, τ p.2)) ((D.τc.comp continuousOn_fst fun p hp => hp.1).prodMk
    (D.τc.comp continuousOn_snd fun p hp => hp.2.1)) hm', fun p hp => D.dsec.2 _ (hm' p hp)⟩

theorem Ld.lc (D : Ld B Y F y j β τ ρ l d) (hL : PairLift (closure H) F L) : ContinuousOn (fun p : ℝ × ℝ => L (β p.1) (β p.2)) (secantDomain (Ioc l 1)) :=
  hL.1.comp (f := fun p : ℝ × ℝ => (β p.1, β p.2)) ((D.βc.comp continuousOn_fst fun _ hp => hp.1).prodMk
    (D.βc.comp continuousOn_snd fun _ hp => hp.2.1)) fun _ hp => ⟨D.cl hp.1, D.cl hp.2.1, D.ne hp.1 hp.2.1 hp.2.2⟩

theorem Ld.sec2 (D : Ld B Y F y j β τ ρ l d) (hL : PairLift (closure H) F L) :
    liftedSecants (Ioo l 1) (fun r => Y.pos (τ r)) fun r r' => B.arg (ρ r) (ρ r') + L (β r) (β r') := by
  have hoo : Ioo l 1 ⊆ Ioc l 1 := Ioo_subset_Ioc_self
  refine ⟨D.sec.1.add ((D.lc hL).mono fun p hp => ⟨hoo hp.1, hoo hp.2.1, hp.2.2⟩), fun p hp => ?_⟩
  have h3 := N27_3Fin.pairLift_add hL (D.cl (hoo hp.1)) (D.cl (hoo hp.2.1)) (D.sec.2 p hp)
  show ArgOf _ (Y.pos (τ p.2) - Y.pos (τ p.1))
  rw [D.βY _ (hoo hp.1), D.βY _ (hoo hp.2.1)]; exact h3

/-- **The turns of the two rays agree**, since both have the flow line heights. -/
theorem Ld.turns (D : Ld B Y F y j β τ ρ l d) (hχ : 0 < chi k) (oB : B.offset = 0) (oY : Y.offset = 0) (fd : DifferentiableOn ℂ F H) (fm : MapsTo F H H)
    (hα : ContinuousOn α H) (hL : PairLift (closure H) F L) (hdg : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (α w)))
    (hg : g = coordField hWin F α (chi k) h) (gP : ∀ s ∈ B.I, Seat k g B s) (gS : ∀ s ∈ Y.I, Seat k h Y s) :
    ∀ r ∈ Ioo l 1, ∀ r' ∈ Ioo l 1, r < r' → B.arg (ρ r) (ρ r') + L (β r) (β r') = Y.arg (τ r) (τ r') := by
  have hoo : Ioo l 1 ⊆ Ioc l 1 := Ioo_subset_Ioc_self
  obtain ⟨n, hn⟩ := lifts_int D.lt (N27_5.liftedSecants_mono hoo D.sec1) (D.sec2 hL)
  suffices hn0 : n = 0 by
    intro r hr r' hr' h
    have := hn r hr r' hr' h
    rwa [hn0, Int.cast_zero, zero_mul, add_zero] at this
  set r := (l + 1) / 2 with hr
  have hrI : r ∈ Ioo l 1 := ⟨by linarith [D.lt], by linarith [D.lt]⟩
  have hN' : Ioo l 1 ∈ 𝓝 r := Ioo_mem_nhds hrI.1 hrI.2
  set x : Passage := ⟨Ioo l 1, fun r => Y.pos (τ r), fun r r' => Y.arg (τ r) (τ r'), 0⟩ with hx
  have τY : ∀ t ∈ Ioo l 1, τ t ∈ Y.I := fun t ht => D.dI (D.sd t (hoo ht))
  have C1 : Carries k 0 (points hWin) F L (reoff x (chi k * (n * fullTurn))) B (Ioo l 1) ρ := by
    refine ⟨fun _ h => h, fun t ht => (D.ρI t ht).1, D.ρm, D.ρc, fun t ht => ?_, fun t ht t' ht' h => ?_⟩
    · rw [← (D.ρI t ht).2]; exact ⟨D.βH t ht, (D.βY t (hoo ht)).symm⟩
    · show chi k * (n * fullTurn) + 0 + chi k * Y.arg (τ t) (τ t') = B.offset + chi k * (B.arg (ρ t) (ρ t') + L (B.pos (ρ t)) (B.pos (ρ t')))
      rw [← (D.ρI t ht).2, ← (D.ρI t' ht').2, hn t ht t' ht' h, oB]; ring
  have C2 : ∀ W : Window, (∀ t ∈ Ioo l 1, Y.pos (τ t) ∈ points W) → Carries k 0 (points W) id (fun _ _ => 0) (reoff x 0) Y (Ioo l 1) τ := fun W hW =>
    ⟨fun _ h => h, τY, D.τm.mono hoo, D.τc.mono hoo, fun t ht => ⟨hW t ht, rfl⟩, fun t ht t' ht' h => by
        show (0:ℝ) + 0 + chi k * Y.arg (τ t) (τ t') = Y.offset + chi k * (Y.arg (τ t) (τ t') + 0)
        rw [oY]; ring⟩
  have hxH : ∀ t ∈ Ioo l 1, Y.pos (τ t) ∈ points hWin := fun t ht => by rw [D.βY t (hoo ht)]; exact fm (D.βH t ht)
  have sB := (gP (ρ r) (D.ρI r hrI).1).self_of_nhds
  have sY := (gS (τ r) (τY r hrI)).self_of_nhds
  have hLo : PairLift (points hWin) F L := N27_3Fin.pairLift_mono hL subset_closure
  have h1 : Banked k h (reoff x (chi k * (n * fullTurn))) r := by
    refine N62_8Fin.banked_carry (V := hWin) (W := hWin) (O := hWin) (h' := g) le_rfl fd ?_ fm hα hLo hdg ?_ C1 hN' rfl sB.1
    · intro w hw w' hw' e
      by_contra hne
      have h2 := (hLo.2 w hw w' hw' hne).1.1
      exact h2 (by rw [e, sub_self, zero_div])
    · rw [N21_2.restrictField_self, N25_2Pin.shift_zero]; exact hg
  have h2 := N79_1RulCal.banked_ride (O := hWin) (W := hWin) (U := hWin) (g := h) (h := h) le_rfl le_rfl (by rw [N25_2Pin.shift_zero]) (C2 hWin hxH) hN' sY.1
  have h3 := N79_1RulCal.sided_ride (C2 ⊤ fun _ _ => trivial) hN' (sY.2.up (subset_univ _))
  have e := N79_1RulCal.off_eq (W := hWin) le_rfl le_rfl rfl (c := x) (hxH r hrI) h1 h2 h3
  have hft : fullTurn ≠ 0 := Real.two_pi_pos.ne'
  have h4 : (n : ℝ) = 0 := ((mul_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hχ.ne')).resolve_right hft)
  exact_mod_cast h4

/-- **The record**, from the late times. -/
theorem Ld.record (D : Ld B Y (localCoord f) y j β τ ρ l d) (hL : PairLift (closure H) (localCoord f) L) (fc : ContinuousOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w))
    (hn : ∀ r ∈ Ioo l 1, ∀ r' ∈ Ioo l 1, r < r' → B.arg (ρ r) (ρ r') + L (β r) (β r') = Y.arg (τ r) (τ r')) : Rec f L Y y j := by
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
  refine ⟨b, r₀, τ 1, r01, rfl, D.βc.mono hIc, bsec, D.β1, fun r hr => D.βH r (hIo hr), fun r hr => ?_, ⟨d, hd, D.dI, D.dc, D.di, D.dsec⟩, ?_,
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
theorem exists_rec (hk : flowing k) (hu : u ∈ H) (gP : Good k bP u g) (gS : Good k bS z h)
    (wP : Wlk u (halfRay k 0 bP u g) (halfPath k 0 bP u g) (realPt y)) (wS : Wlk z (halfRay k 0 bS z h) (halfPath k 0 bS z h) q)
    (hpre : ((halfPath k 0 bP u g).map f).Prefix (halfPath k 0 bS z h)) (fc : ContinuousOn f (closure half)) (fi : InjOn f (closure half))
    (ff : ∀ w ∈ closure H, f (pt w) = pt (localCoord f w)) (fd : DifferentiableOn ℂ (localCoord f) H) (fm : MapsTo (localCoord f) H H)
    (hα : ContinuousOn α H) (hL : PairLift (closure H) (localCoord f) L) (hdg : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (α w)))
    (hg : g = coordField hWin (localCoord f) α (chi k) h) (hin : f (realPt y) ∈ half) (hj : (rayPa k bP u g).terminalIndex y j) :
    Rec f L (rayPa k bS z h) y j := by
  have oB : ∀ (b : Steps) (z : ℂ) (G : HField), (rayPa k b z G).offset = 0 := fun b z G => by
    show -0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = 0; push_cast; ring
  obtain ⟨β, τ, ρ, l, d, D⟩ := exists_ld hu gP.fine gS.fine wP wS hpre fc fi ff hin hj
  exact D.record hL fc ff (D.turns (N43_1Fin.chi_pos hk) (oB _ _ _) (oB _ _ _) fd fm hα hL hdg hg gP.seat gS.seat)

end IGBlueprint.Lib.N78_Msm
