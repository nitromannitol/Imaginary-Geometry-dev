import IGBlueprint.ContourCells
import IGBlueprint.Lib.N34_3_Close
import IGBlueprint.Lib.N34_4PocketChoice
import IGBlueprint.S34CellsData
import IGBlueprint.Lib.N32_3Fin
import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N34_4_MarkedCode
import IGBlueprint.Lib.N34_4RoomDefs
import IGBlueprint.Lib.N34_4DiskFactor
import IGBlueprint.Lib.N34_4OfChordMeas
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N32_3FinCl
import IGBlueprint.Lib.N31_7FinWorld
import IGBlueprint.Lib.N28_2FinPerTop
import IGBlueprint.Lib.N28_2P9
import IGBlueprint.Lib.N28_2P5
import IGBlueprint.Lib.N28_2P8d
import IGBlueprint.Lib.N34_4RoomField
import IGBlueprint.Lib.N34_4InnerTwins
import IGBlueprint.Lib.N34_4RaySample
import IGBlueprint.Lib.N34_4BandDefs
import IGBlueprint.Lib.N34_4NearSeed
import IGBlueprint.Lib.N34_4LtArms
import IGBlueprint.Lib.N34_4ReadTwins
import IGBlueprint.Lib.N34_4WallStep
import IGBlueprint.Lib.N34_4BandTraversal
import IGBlueprint.Lib.N34_4BounceTwins
import IGBlueprint.Lib.N34_4Assembly
import IGBlueprint.Lib.N32_2Closed

/-
# 34.4: the reading of the band traversal

`bandReadingStep_of` is `BandReadingStep` from the rooms of every sample and `Pieces`: three nodes, the way a ray
leaves a room (`arm_exit`), and the two facts on the contacts of two rays (`PairOrder`, `PairDir`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

/-! ### Words of `BandReadingRoot2` -/

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Words -/

/-- The record of a chart. -/
abbrev RoomCode := Window × SphereMap × ℝ

/-- The order of the visits to the seeds of the room. -/
def roomOrder (c : Contour) (W : Window) (q : ℕ → ℂ) (i j : ℕ) : Bool :=
  decide (q i ∈ points W ∧ q j ∈ points W ∧ c.through (q i) < c.through (q j))

/-! ### The sample -/

def sc (k : ℝ) (h : Ω → PlaneField) (x : Ω) : Contour := ordinaryContour k (h x)

def sl (k : ℝ) (z w : ℂ) (L R : Ω → Ray) (x : Ω) : Lens := diskAt k (wallData L R x) .right (w - z)

def sJ (k : ℝ) (P : Measure Ω) (z w : ℂ) (h : Ω → PlaneField) : Measure Ω :=
  P.restrict {x | w ∈ points ((sc k h x).openSide z .right)}

structure BandData (k : ℝ) (P : Measure Ω) (z w : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray) : Prop where
  two : 2 < k
  four : k < 4
  prob : IsProbabilityMeasure P
  left : ordinarySample P (.plane (period k)) k z (π/2) h L
  right : ordinarySample P (.plane (period k)) k z (-π/2) h R
  disks : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e
  code : Recovers (sJ k P z w h) (wallData L R) (fun x => (sl k z w L R x).chartCode)


open IGBlueprint.Lib.N28_4Fin (sd plaw cw Pr lg Mat pass)
open IGBlueprint.Lib.N28_2Fin (Co neg ratC)
open IGBlueprint.Lib.N31_7Fin (Fork)
open IGBlueprint.Lib.N32_1Fin (World Lt pth)
open IGBlueprint.Lib.N28_2FinPer (PairLand)
open IGBlueprint.Lib.N28_2P5 (Kn)

/-- The pieces of the reading that are still open, and the nodes it uses. -/
structure Pieces : Prop where
  h27_5 : N28_4Fin.Frozen27_5
  h28_2 : N28_4Fin.Frozen28_2
  h28_3 : type_of% @IGBlueprint.n28_3
  /-- D1 (`arm_exit`). -/
  armExit : ∀ {k : ℝ} {F : WPField (sd k).r → PlaneRay} {z : ℂ} {L R : PlaneField → Ray} (B : RoomData k (plaw (sd k)) z id L R) (hF : PlaneVersion (sd k) F) (w : ℂ),
    ∀ᵐ x ∂sJ k (plaw (sd k)) z w id, ∃ (own : ℝ → ℂ) (r₀ : ℝ), ∀ u ∈ N32_3Fin.seeds z,
      u ∈ points ((sl k z w L R x).window z) →
      ∃ s, ArmAt (sl k z w L R x) z (pth (N32_1Fin.rays F (π/2) x) u) own r₀ s ∧
        ExitLift (sl k z w L R x) z u (pth (N32_1Fin.rays F (π/2) x) u) s
  /-- Contacts of two rays keep one order. -/
  pairOrder : ∀ {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (z : ℂ),
    ∀ᵐ h ∂plaw (sd k), PairOrder F (N32_3Fin.seeds z) h
  /-- At a first contact the wall is ahead. -/
  pairDir : ∀ {k : ℝ} (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (z : ℂ),
    ∀ᵐ h ∂plaw (sd k), PairDir F (N32_3Fin.seeds z) h

variable {k : ℝ} {hk : flowing k} {hG : PlaneGraph (sd k)} {F : WPField (sd k).r → PlaneRay} {S : Set ℂ}
  {h₁ h₂ : PlaneField}

/-- B2, between contacts. No freshness is needed, so it holds at self-touches too (k > 8/3). -/
theorem inner_twins (A₁ : RaySampleGood hk hG F S h₁) (A₂ : RaySampleGood hk hG F S h₂) (hS : dyadicSeeds ⊤ ⊆ S)
    {W : Window} (hW : SameOn k W h₁ h₂) {u : ℂ} (hu : u ∈ S) {s t : ℝ}
    (hp : PastEq (pth (N32_1Fin.rays F (π/2) h₁) u) (pth (N32_1Fin.rays F (π/2) h₂) u) s t)
    (hs : pth (N32_1Fin.rays F (π/2) h₁) u s ∈ points W) :
    Beyond (pth (N32_1Fin.rays F (π/2) h₁) u) (pth (N32_1Fin.rays F (π/2) h₂) u) s t := by
  exact inner_twins_of hk A₁.world A₂.world (A₁.fork (π/2) (mem_insert _ _))
    (fun a b hab u hu => A₁.read u hu a b hab) (fun a b hab u hu => A₂.read u hu a b hab) hS hW hu hp hs

theorem ExitLift.liftTo {l : Lens} {z u : ℂ} {x : ℝ → ℂ} {s s' : ℝ} (h : ExitLift l z u x s) (hs : s' < s) :
    LiftTo l z u x s' := by
  obtain ⟨β, b, ⟨h1, h2, h3, h4, h5⟩, hne, -⟩ := h
  exact ⟨β, b, ⟨h1.mono (Iic_subset_Iic.2 hs.le), h2, h3, h4, fun r hr => h5 r (hr.trans hs.le)⟩,
    fun r hr => hne r (lt_of_le_of_lt hr hs)⟩

/-- Two log lifts of arms which run through the same points, with the same starting value, agree. -/
theorem lift_agree {x y β γ : ℝ → ℂ} {z b : ℂ} {s t t' m : ℝ} (σ : Iic s ≃o Iic t')
    (hσ : ∀ r : Iic s, y (σ r) = x r) (hm : m ≤ s) (hmt : (σ ⟨m, hm⟩ : ℝ) ≤ t)
    (hβ : ContinuousOn β (Iic s)) (hγ : ContinuousOn γ (Iic t))
    (hβb : Tendsto β atBot (𝓝 b)) (hγb : Tendsto γ atBot (𝓝 b))
    (hx : ∀ r ≤ s, Complex.exp (β r) + z = x r) (hy : ∀ r ≤ t, Complex.exp (γ r) + z = y r) :
    γ (σ ⟨m, hm⟩) = β m := by
  set τ : ℝ → ℝ := fun r => (σ ⟨min r s, show min r s ∈ Iic s from min_le_right r s⟩ : ℝ) with hτ
  have hτc : Continuous τ := continuous_subtype_val.comp
    (σ.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))
  have hτv : ∀ (r : ℝ) (hr : r ≤ s), τ r = σ ⟨r, hr⟩ := fun r hr =>
    congrArg (fun a : Iic s => (σ a : ℝ)) (Subtype.ext (min_eq_left hr))
  have hτm : Monotone τ := fun a a' h => σ.monotone (Subtype.mk_le_mk.2 (min_le_min_right s h))
  have hτt : MapsTo τ (Iic m) (Iic t) := fun r hr =>
    (hτm hr).trans (le_of_eq_of_le (hτv m hm) hmt)
  have hτb : Tendsto τ atBot atBot := by
    refine tendsto_atBot.2 fun M => ?_
    set a := σ.symm ⟨min M t', show min M t' ∈ Iic t' from min_le_right M t'⟩ with ha
    filter_upwards [eventually_le_atBot (a : ℝ)] with r hr
    refine (hτm hr).trans ?_
    rw [hτv a a.2]
    change (σ a : ℝ) ≤ M
    rw [ha, σ.apply_symm_apply]
    exact min_le_left _ _
  set d : ℝ → ℂ := fun r => γ (τ r) - β r with hd
  have hdc : ContinuousOn d (Iic m) :=
    (hγ.comp hτc.continuousOn hτt).sub (hβ.mono (Iic_subset_Iic.2 hm))
  have hd1 : ∀ r ≤ m, ∃ n : ℤ, ‖d r‖ = |(n : ℝ)| * (2 * π) := by
    intro r hr
    have hrs := hr.trans hm
    have h1 : Complex.exp (γ (τ r)) = Complex.exp (β r) := by
      have e1 := hy (τ r) (hτt hr)
      rw [hτv r hrs, hσ ⟨r, hrs⟩] at e1
      rw [hτv r hrs]
      exact add_right_cancel (e1.trans (hx r hrs).symm)
    have h2 : Complex.exp (d r) = 1 := by
      rw [hd, Complex.exp_sub, h1, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
    refine ⟨n, ?_⟩
    rw [hn]
    simp [abs_of_pos Real.pi_pos]
  have hd0 : d m = 0 := by
    by_contra h
    have h2π : 2 * π ≤ ‖d m‖ := by
      obtain ⟨n, hn⟩ := hd1 m le_rfl
      have hn0 : n ≠ 0 := by
        rintro rfl
        exact h (norm_eq_zero.1 (by simpa using hn))
      have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [hn]
      exact le_mul_of_one_le_left (by positivity) this
    have hlim : Tendsto (fun r => ‖d r‖) atBot (𝓝 0) := by
      have := ((hγb.comp hτb).sub hβb).norm
      rwa [sub_self, norm_zero] at this
    obtain ⟨r, hr1, hr2⟩ :=
      ((hlim.eventually (gt_mem_nhds Real.pi_pos)).and (eventually_le_atBot m)).exists
    obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hr2 (hdc.norm.mono Icc_subset_Iic_self)
      (show π ∈ Icc ‖d r‖ ‖d m‖ from ⟨hr1.le, le_trans (by linarith [Real.pi_pos]) h2π⟩)
    obtain ⟨n, hn⟩ := hd1 c hc.2
    have h3 : |(n : ℝ)| * 2 = 1 := by
      have h4 : (|(n : ℝ)| * 2) * π = 1 * π := by
        rw [one_mul, mul_assoc, ← hn]; exact hcv
      exact mul_right_cancel₀ Real.pi_ne_zero h4
    have h5 : |n| * 2 = 1 := by exact_mod_cast h3
    omega
  have h6 := sub_eq_zero.1 hd0
  rwa [hτv m hm] at h6

variable {z w : ℂ} {L R : PlaneField → Ray}

/-- `w` in the open side: that event is null measurable. From `n32_3` (walls recover the side). -/
theorem null_mark (B : RoomData k (plaw (sd k)) z id L R) (w : ℂ) :
    NullMeasurableSet {x : PlaneField | w ∈ points ((sc k id x).openSide z .right)} (plaw (sd k)) := by
  have hf : flowing k := ⟨lt_trans (by norm_num) B.two, B.four⟩
  have hw := N32_3Fin.n32_3 k (plaw (sd k)) z id L R hf B.prob B.left B.right
  have hs := hw.2.2.2.2
  obtain ⟨hFP, g, hgm, hgae⟩ := hs.1 Side.right
  have hm : MeasurableSet (g ⁻¹' {d : Window | ({w} : Set ℂ) ⊆ points d}) :=
    hgm (measurableSet_window_contains isCompact_singleton)
  refine (hFP.nullMeasurableSet_preimage hm).congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hgae] with x hx
  have hx' : g (wallData L R x) = (sc k id x).openSide z .right := hx
  show ({w} : Set ℂ) ⊆ points (g (wallData L R x)) ↔ _
  rw [hx', singleton_subset_iff]

/-- D0. The same chart and the same field in it: the two plane fields agree on the window. Suppliers: `Lens.valid`,
`lens_unsigned_apply`, `push_unique` (N34_4PullPlane, N34_4PushRead); `wallSection` differs from the field by a multiple
of the period. -/
theorem same_room (B : RoomData k (plaw (sd k)) z id L R) (w : ℂ) :
    ∃ D : Set PlaneField, (∀ᵐ x ∂sJ k (plaw (sd k)) z w id, x ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D,
      (sl k z w L R x).chartCode = (sl k z w L R y).chartCode →
      (sl k z w L R x).unsigned k z (wallSection k L id x) = (sl k z w L R y).unsigned k z (wallSection k L id y) →
      SameOn k ((sl k z w L R x).window z) x y := by
  set D : Set PlaneField := {x | (sl k z w L R x).valid ∧
    InjOn (fun u => Complex.exp u + z) (points (sl k z w L R x).dom)} with hD
  refine ⟨D, ?_, fun x hx y hy hc hun => ?_⟩
  · filter_upwards [ae_restrict_mem₀ (null_mark B w), ae_restrict_of_ae B.rooms] with x h1 h2
    exact (roomLens_good k z w L R x _ (h2 .right) h1).2.2
  have h := lens_same_field hx.1 hy.1 k z hx.2 hy.2 hc _ _ hun
  have hper : (Seed.flow k 0 0).r = period k := by
    have hk : 0 < k := lt_trans two_pos B.two
    have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
    have hsq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    change (2 - k + fullTurn * 0 / lam k + 2) * (π / Real.sqrt k) =
      2 * π * (2 / Real.sqrt k - Real.sqrt k / 2)
    rw [mul_zero, zero_div, add_zero]
    field_simp
    rw [hsq]
    ring
  set nx : ℤ := (L x).groundIndex with hnx
  set ny : ℤ := (L y).groundIndex with hny
  have e1 : wallSection k L id x = shift x ((nx : ℝ) * period k) := by
    rw [← hper]; rfl
  have e2 : wallSection k L id y = shift y ((ny : ℝ) * period k) := by
    rw [← hper]; rfl
  rw [e1, e2, restrictField_shift, restrictField_shift] at h
  refine ⟨nx - ny, DFunLike.ext _ _ fun ψ => ?_⟩
  have h3 := congrArg (fun T : Fld ((sl k z w L R x).window z) => T ψ) h
  simp only [IGBlueprint.Lib.N30_2Ker.shift_apply] at h3 ⊢
  push_cast
  linear_combination h3

/-! ### Time changes (proved) -/

theorem pastEq_top {x y : ℝ → ℂ} {s t : ℝ} (σ : Iic s ≃o Iic t) (h : ∀ r : Iic s, y (σ r) = x r) : y t = x s := by
  have h1 := h ⊤
  rwa [OrderIso.map_top] at h1

/-- A time change as a function on the line. -/
def timeFun {s t : ℝ} (σ : Iic s ≃o Iic t) (r : ℝ) : ℝ := σ ⟨min r s, min_le_right r s⟩

theorem timeFun_cont {s t : ℝ} (σ : Iic s ≃o Iic t) : Continuous (timeFun σ) :=
  continuous_subtype_val.comp (σ.continuous.comp ((continuous_id.min continuous_const).subtype_mk _))

theorem timeFun_eq {s t r : ℝ} (σ : Iic s ≃o Iic t) (hr : r ≤ s) : timeFun σ r = σ ⟨r, hr⟩ := by
  have : (⟨min r s, min_le_right r s⟩ : Iic s) = ⟨r, hr⟩ := Subtype.ext (min_eq_left hr)
  unfold timeFun; rw [this]

/-- If two time changes into `y` could be interchanged step by step down to minus infinity, `x` would return to its
starting point. -/
theorem descent {x : ℝ → ℂ} {u : ℂ} (hbot : Tendsto x atBot (𝓝 u)) {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) {r : ℝ} (hne : x r ≠ u)
    (hstep : ∀ ρ ≤ r, ∃ ρ' < ρ, g ρ' = f ρ ∧ x ρ' = x ρ) : ∃ a ≤ r, f a = g a := by
  choose! n hn using hstep
  set a : ℕ → ℝ := fun i => n^[i] r with ha
  have hsucc : ∀ i, a (i+1) = n (a i) := fun i => Function.iterate_succ_apply' n i r
  have hle : ∀ i, a i ≤ r := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [hsucc]; exact (hn _ ih).1.le.trans ih
  have hx : ∀ i, x (a i) = x r := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hsucc, (hn _ (hle i)).2.2, ih]
  have hanti : Antitone a := antitone_nat_of_succ_le fun i => by
    rw [hsucc]; exact (hn _ (hle i)).1.le
  have hlim : Tendsto a atTop atBot ∨ ∃ l, Tendsto a atTop (𝓝 l) := by
    by_cases h : BddBelow (range a)
    · exact Or.inr ⟨_, tendsto_atTop_ciInf hanti h⟩
    · refine Or.inl (tendsto_atBot.2 fun b => ?_)
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := not_bddBelow_iff.1 h b
      exact eventually_atTop.2 ⟨i, fun j hj => (hanti hj).trans hi.le⟩
  rcases hlim with h | ⟨l, hl⟩
  · have h1 : Tendsto (fun i => x (a i)) atTop (𝓝 u) := hbot.comp h
    simp only [hx] at h1
    exact absurd (tendsto_nhds_unique tendsto_const_nhds h1) hne
  · have hl' : Tendsto (fun i => a (i+1)) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun i => g (a (i+1))) atTop (𝓝 (g l)) := (hg.tendsto l).comp hl'
    have h2 : (fun i => g (a (i+1))) = fun i => f (a i) := by
      funext i; rw [hsucc]; exact (hn _ (hle i)).2.1
    rw [h2] at h1
    refine ⟨l, le_of_tendsto' hl hle, ?_⟩
    exact tendsto_nhds_unique ((hf.tendsto l).comp hl) h1

/-- The time change between two paths is unique. -/
theorem iso_unique {x y : ℝ → ℂ} {u : ℂ} (hy : ∀ s, N28_2Fin.LocArc y s) (hbot : Tendsto x atBot (𝓝 u))
    (hne : ∀ r, x r ≠ u) {s t s' t' : ℝ} (σ : Iic s ≃o Iic t) (σ' : Iic s' ≃o Iic t')
    (h : ∀ r : Iic s, y (σ r) = x r) (h' : ∀ r : Iic s', y (σ' r) = x r) {r : ℝ} (hr : r ≤ s) (hr' : r ≤ s') :
    timeFun σ r = timeFun σ' r := by
  set f := timeFun σ with hf
  set g := timeFun σ' with hg
  have hfc : Continuous f := timeFun_cont σ
  have hgc : Continuous g := timeFun_cont σ'
  have hyf : ∀ ρ ≤ r, y (f ρ) = x ρ := fun ρ hρ => by
    rw [hf, timeFun_eq σ (hρ.trans hr)]; exact h _
  have hyg : ∀ ρ ≤ r, y (g ρ) = x ρ := fun ρ hρ => by
    rw [hg, timeFun_eq σ' (hρ.trans hr')]; exact h' _
  by_contra hcon
  set A : Set ℝ := {ρ | f ρ = g ρ} ∩ Iic r with hA
  have hAc : IsClosed A := (isClosed_eq hfc hgc).inter isClosed_Iic
  rcases A.eq_empty_or_nonempty with he | hne'
  · have hdiff : ∀ ρ ≤ r, f ρ ≠ g ρ := fun ρ hρ e => by
      have : ρ ∈ A := ⟨e, hρ⟩
      rw [he] at this
      exact this
    have hsign : ∀ F G : ℝ → ℝ, Continuous F → Continuous G → (∀ ρ ≤ r, F ρ ≠ G ρ) → F r < G r →
        ∀ ρ ≤ r, F ρ < G ρ := by
      intro F G hF hG hd hlt ρ hρ
      by_contra hc
      have h0 : (0:ℝ) ∈ Icc ((fun a => G a - F a) ρ) ((fun a => G a - F a) r) :=
        ⟨by simp only; linarith [not_lt.1 hc], by simp only; linarith⟩
      obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc hρ (hG.sub hF).continuousOn h0
      have hb0' : G b - F b = 0 := hb0
      exact hd b hb.2 (by linarith)
    rcases lt_or_gt_of_ne (hdiff r le_rfl) with hlt | hlt
    · have hall := hsign f g hfc hgc hdiff hlt
      obtain ⟨a, ha, e⟩ := descent hbot hfc hgc (hne r) (fun ρ hρ => by
        have hρs' : ρ ≤ s' := hρ.trans hr'
        have h1 : f ρ ≤ t' := (hall ρ hρ).le.trans (by
          rw [hg, timeFun_eq σ' hρs']; exact (σ' ⟨ρ, hρs'⟩).2)
        set q := σ'.symm ⟨f ρ, h1⟩ with hq
        have hgq : g q = f ρ := by rw [hg, timeFun_eq σ' q.2, hq]; simp
        have hqρ : (q : ℝ) < ρ := by
          have h2 : σ' q < σ' ⟨ρ, hρs'⟩ := by
            rw [hq, σ'.apply_symm_apply]
            change f ρ < (σ' ⟨ρ, hρs'⟩ : ℝ)
            rw [← timeFun_eq σ' hρs']
            exact hall ρ hρ
          exact σ'.lt_iff_lt.1 h2
        refine ⟨q, hqρ, hgq, ?_⟩
        rw [← hyg q (hqρ.le.trans hρ), hgq, hyf ρ hρ])
      exact hdiff a ha e
    · have hall := hsign g f hgc hfc (fun ρ hρ => (hdiff ρ hρ).symm) hlt
      obtain ⟨a, ha, e⟩ := descent hbot hgc hfc (hne r) (fun ρ hρ => by
        have hρs : ρ ≤ s := hρ.trans hr
        have h1 : g ρ ≤ t := (hall ρ hρ).le.trans (by
          rw [hf, timeFun_eq σ hρs]; exact (σ ⟨ρ, hρs⟩).2)
        set q := σ.symm ⟨g ρ, h1⟩ with hq
        have hfq : f q = g ρ := by rw [hf, timeFun_eq σ q.2, hq]; simp
        have hqρ : (q : ℝ) < ρ := by
          have h2 : σ q < σ ⟨ρ, hρs⟩ := by
            rw [hq, σ.apply_symm_apply]
            change g ρ < (σ ⟨ρ, hρs⟩ : ℝ)
            rw [← timeFun_eq σ hρs]
            exact hall ρ hρ
          exact σ.lt_iff_lt.1 h2
        refine ⟨q, hqρ, hfq, ?_⟩
        rw [← hyf q (hqρ.le.trans hρ), hfq, hyg ρ hρ])
      exact hdiff a ha e.symm
  · have hbdd : BddAbove A := ⟨r, fun _ h => h.2⟩
    set a := sSup A with ha
    have haA : a ∈ A := hAc.csSup_mem hne' hbdd
    have har : a < r := lt_of_le_of_ne haA.2 fun e => hcon (e ▸ haA.1)
    obtain ⟨d, hd, -, hinj⟩ := hy (f a)
    have hnb : Ioo (f a - d) (f a + d) ∈ 𝓝 (f a) := Ioo_mem_nhds (by linarith) (by linarith)
    have h1 : ∀ᶠ ρ in 𝓝 a, f ρ ∈ Ioo (f a - d) (f a + d) := hfc.continuousAt.preimage_mem_nhds hnb
    have h2 : ∀ᶠ ρ in 𝓝 a, g ρ ∈ Ioo (f a - d) (f a + d) :=
      hgc.continuousAt.preimage_mem_nhds (haA.1 ▸ hnb)
    obtain ⟨ρ, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT har : Ioo a r ∈ 𝓝[>] a)).exists
    have e : f ρ = g ρ := hinj (Ioo_subset_Icc_self h3) (Ioo_subset_Icc_self h4)
      (by rw [hyf ρ h5.2.le, hyg ρ h5.2.le])
    exact absurd (le_csSup hbdd ⟨e, h5.2.le⟩) (not_le.2 h5.1)

theorem pastEq_mono {x y : ℝ → ℂ} {s t s' : ℝ} (h : PastEq x y s t) (hs : s' ≤ s) : ∃ t', PastEq x y s' t' := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ ⟨s', hs⟩, StrictMono.orderIsoOfSurjective
    (fun r : Iic s' => (⟨(σ ⟨r, le_trans r.2 hs⟩ : ℝ), σ.monotone (show (⟨r, le_trans r.2 hs⟩ : Iic s) ≤ ⟨s', hs⟩ from r.2)⟩ :
      Iic (σ ⟨s', hs⟩ : ℝ))) (fun a b hab => σ.strictMono (show (⟨a, le_trans a.2 hs⟩ : Iic s) < ⟨b, le_trans b.2 hs⟩ from hab))
    (fun τ => ?_), fun r => hσ _⟩
  have hτ : (τ : ℝ) ≤ t := le_trans τ.2 (σ ⟨s', hs⟩).2
  have h1 : σ.symm ⟨τ, hτ⟩ ≤ ⟨s', hs⟩ := by
    rw [← σ.le_iff_le, σ.apply_symm_apply]; exact τ.2
  refine ⟨⟨(σ.symm ⟨τ, hτ⟩ : ℝ), h1⟩, Subtype.ext ?_⟩
  change (σ (σ.symm ⟨τ, hτ⟩) : ℝ) = τ
  rw [σ.apply_symm_apply]

/-- Agreement up to every time before `T` is agreement up to `T`. -/
theorem pastEq_sup {x y : ℝ → ℂ} {u : ℂ} (hx : Continuous x) (hyc : Continuous y) (hy : ∀ s, N28_2Fin.LocArc y s)
    (hbot : Tendsto x atBot (𝓝 u)) (hne : ∀ r, x r ≠ u) (htop : Tendsto y atTop (Bornology.cobounded ℂ)) {T : ℝ}
    (hG : ∀ s < T, ∃ t, PastEq x y s t) : ∃ t, PastEq x y T t := by
  choose! F σ hσ using hG
  have huniq : ∀ r s, s < T → ∀ hr : r ≤ s, r < T → ∀ hsT : s < T, ∀ rT : r < T,
      timeFun (σ s hsT) r = F r := by
    intro r s _ hr rT hsT _
    rw [iso_unique hy hbot hne (σ s hsT) (σ r rT) (hσ s hsT) (hσ r rT) hr le_rfl, timeFun_eq _ le_rfl]
    exact congrArg Subtype.val ((σ r rT).map_top)
  have hmono : StrictMonoOn F (Iio T) := by
    intro a ha b hb hab
    have h1 : (σ b hb ⟨a, hab.le⟩ : ℝ) = F a := by
      rw [← timeFun_eq (σ b hb) hab.le]; exact huniq a b hb hab.le ha hb ha
    have h2 : (σ b hb ⟨b, (le_rfl : b ≤ b)⟩ : ℝ) = F b := by
      rw [← timeFun_eq (σ b hb) (le_rfl : b ≤ b)]; exact huniq b b hb le_rfl hb hb hb
    have h3 : (σ b hb ⟨a, hab.le⟩ : ℝ) < σ b hb ⟨b, (le_rfl : b ≤ b)⟩ :=
      (σ b hb).strictMono (show (⟨a, hab.le⟩ : Iic b) < ⟨b, (le_rfl : b ≤ b)⟩ from hab)
    rwa [h1, h2] at h3
  have hyF : ∀ r < T, y (F r) = x r := fun r hr => pastEq_top (σ r hr) (hσ r hr)
  have hbdd : BddAbove (F '' Iio T) := by
    have hK : IsCompact (x '' Icc (T-1) T) := isCompact_Icc.image hx
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
    have h1 : ∀ᶠ v in atTop, y v ∉ Metric.closedBall (0:ℂ) M :=
      htop.eventually (Metric.isBounded_closedBall : Bornology.IsBounded (Metric.closedBall (0:ℂ) M)).compl
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨max N (F (T-1)), ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    rcases le_total r (T-1) with h | h
    · exact le_max_of_le_right (hmono.monotoneOn hr (by simp : T - 1 < T) h)
    · refine le_max_of_le_left (not_lt.1 fun hlt => hN _ hlt.le ?_)
      rw [hyF r hr]
      exact hM ⟨r, ⟨h, le_of_lt hr⟩, rfl⟩
  set tT := sSup (F '' Iio T) with htT
  have hlt : ∀ r < T, F r < tT := by
    intro r hr
    have h2 : (r+T)/2 < T := by linarith
    exact (hmono hr h2 (by linarith : r < (r+T)/2)).trans_le (le_csSup hbdd ⟨_, h2, rfl⟩)
  have hval : y tT = x T := by
    have h1 : Tendsto F (𝓝[<] T) (𝓝 tT) := hmono.monotoneOn.tendsto_nhdsLT hbdd
    have h2 : Tendsto (fun r => y (F r)) (𝓝[<] T) (𝓝 (y tT)) := (hyc.tendsto _).comp h1
    have h3 : Tendsto (fun r => y (F r)) (𝓝[<] T) (𝓝 (x T)) :=
      (hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun r hr => (hyF r hr).symm)
    exact tendsto_nhds_unique h2 h3
  set G : Iic T → Iic tT := fun r =>
    if h : (r : ℝ) < T then ⟨F r, (hlt r h).le⟩ else ⟨tT, (le_rfl : tT ≤ tT)⟩ with hGdef
  have hGs : StrictMono G := by
    intro a b hab
    have ha : (a : ℝ) < T := lt_of_lt_of_le hab b.2
    by_cases hb : (b : ℝ) < T
    · simp only [hGdef, dif_pos ha, dif_pos hb]
      exact hmono ha hb hab
    · simp only [hGdef, dif_pos ha, dif_neg hb]
      exact hlt _ ha
  have hGsur : Function.Surjective G := by
    intro τ
    rcases (show (τ : ℝ) ≤ tT from τ.2).eq_or_lt with h | h
    · exact ⟨⟨T, (le_rfl : T ≤ T)⟩, by simp only [hGdef, lt_irrefl, dif_neg, not_false_eq_true]; exact Subtype.ext h.symm⟩
    · obtain ⟨_, ⟨r, hr, rfl⟩, hτ⟩ := exists_lt_of_lt_csSup (⟨_, T-1, by simp, rfl⟩ : (F '' Iio T).Nonempty) h
      have hr' : r < T := hr
      have h1 : (τ : ℝ) ≤ F r := hτ.le
      set q := (σ r hr').symm ⟨τ, h1⟩ with hq
      have hqT : (q : ℝ) < T := lt_of_le_of_lt q.2 hr'
      have h2 : F q = τ := by
        rw [← huniq q r hr' q.2 hqT hr' hqT, timeFun_eq _ q.2]
        change ((σ r hr') q : ℝ) = τ
        rw [hq, (σ r hr').apply_symm_apply]
      exact ⟨⟨q, hqT.le⟩, by simp only [hGdef, dif_pos hqT]; exact Subtype.ext h2⟩
  refine ⟨tT, StrictMono.orderIsoOfSurjective G hGs hGsur, fun r => ?_⟩
  change y (G r : ℝ) = x r
  by_cases h : (r : ℝ) < T
  · simp only [hGdef, dif_pos h]
    exact hyF _ h
  · have e : (r : ℝ) = T := le_antisymm r.2 (not_lt.1 h)
    simp only [hGdef, dif_neg h]
    rw [hval, e]

/-! ### The room (proved) -/

/-- The marked room exists, and it is a lens between the two walls. -/
theorem room_facts {Ω : Type} {h : Ω → PlaneField} {L R : Ω → Ray} {x : Ω}
    (hr : ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e)
    (hw : w ∈ points ((sc k h x).openSide z .right)) :
    (sl k z w L R x).atWalls k (wallData L R x) .right ∧ w ∈ points ((sl k z w L R x).window z) := by
  set V := points ((ordinaryContour k (h x)).openSide z .right) with hV
  obtain ⟨l, hl, hs, hwin⟩ := (hr .right).2.1 (connectedComponentIn V w) ⟨w, hw, rfl⟩
  have hmem : w ∈ points (l.window z) := by
    rw [hwin]; exact mem_connectedComponentIn hw
  have hpts : ∀ l : Lens, points (l.window z) = (fun x => x + z) '' l.physical := fun l =>
    ((Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ l.dom.isOpen)).interior_eq
  have hex : ∃ l : Lens, l.atWalls k (wallData L R x) .right ∧ l.scaled ∧ (w - z) ∈ l.physical := by
    refine ⟨l, hl, hs, ?_⟩
    rw [hpts] at hmem
    obtain ⟨a, ha, e⟩ := hmem
    have : w - z = a := by rw [← e]; ring
    rwa [this]
  have := Classical.epsilon_spec hex
  refine ⟨this.1, ?_⟩
  rw [hpts]
  exact ⟨w - z, this.2.2, by ring⟩

theorem window_facts {l : Lens} {d : Walls} {e : Side} (hl : l.atWalls k d e) (z : ℂ) :
    l.valid ∧ IsOpen (points (l.window z)) ∧ IsPreconnected (points (l.window z)) := by
  refine ⟨hl.1.1, (l.window z).isOpen, ?_⟩
  obtain ⟨a, -, ha⟩ := hl.1.2.1
  have h1 : IsPreconnected (points l.dom) := by rw [ha]; exact isPreconnected_connectedComponentIn
  have e : points (l.window z) = (fun x => x + z) '' (Complex.exp '' points l.dom) :=
    ((Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ l.dom.isOpen)).interior_eq
  rw [e]
  exact (h1.image _ Complex.continuous_exp.continuousOn).image _ (continuous_id.add continuous_const).continuousOn

theorem code_chart {l l' : Lens} (h : l.chartCode = l'.chartCode) :
    l.dom = l'.dom ∧ (∀ z, l.window z = l'.window z) ∧ l.entry = l'.entry ∧ l.exit = l'.exit := by
  have h1 : l.dom = l'.dom := congrArg Prod.fst h
  have h2 : ∀ x ∈ closure half, l.chart x = l'.chart x := fun x hx => by
    have := congrFun (congrArg (fun c => c.2.1) h) x
    simpa [Lens.chartCode, hx] using this
  refine ⟨h1, fun z => ?_, h2 _ ?_, h2 _ ?_⟩
  · unfold Lens.window Lens.physical; rw [h1]
  · exact_mod_cast Lib.N34_4.OfChordMeas.real_mem_cl 0
  · exact Lib.N34_4.OfChordMeas.pole_mem_cl

/-! ### E. The order is read from the room -/

/-- E1. On the canonical sample (`Ω` = plane fields, a standard Borel space). From B1, B2, C1, D0-D3 (B3 enters D2). -/
theorem room_twins (Pc : Pieces) (B : RoomData k (plaw (sd k)) z id L R) (q : ℕ → ℂ) (hq : range q = dyadicSeeds ⊤) (w : ℂ) :
    ∃ D : Set PlaneField, (∀ᵐ x ∂sJ k (plaw (sd k)) z w id, x ∈ D) ∧ ∀ x ∈ D, ∀ y ∈ D,
      (sl k z w L R x).chartCode = (sl k z w L R y).chartCode →
      (sl k z w L R x).unsigned k z (wallSection k L id x) = (sl k z w L R y).unsigned k z (wallSection k L id y) →
      ∀ i j, roomOrder (sc k id x) ((sl k z w L R x).window z) q i j =
        roomOrder (sc k id y) ((sl k z w L R y).window z) q i j := by
  have hf : flowing k := ⟨lt_trans (by norm_num) B.two, B.four⟩
  obtain ⟨hG, ⟨F, hF⟩, -⟩ := N28_4Fin.graph28_3 Pc.h27_5 Pc.h28_2 hf
  set J := sJ k (plaw (sd k)) z w id with hJ
  have hJle : J ≤ plaw (sd k) := Measure.restrict_le_self
  have hJmem : ∀ᵐ x ∂J, w ∈ points ((sc k id x).openSide z .right) := ae_restrict_mem₀ (null_mark B w)
  obtain ⟨D0, hD0, k0⟩ := same_room B w
  obtain ⟨D2, hD2, k2⟩ := wall_step (h28_3 := Pc.h28_3) (B := B) (hk := hf) (hG := hG) (hF := hF) (w := w)
    (hnull := null_mark B w) (hB1 := ae_raySampleGood hf hG hF z) (hO := Pc.pairOrder hf hF z)
    (hQ := Pc.pairDir hf hF z)
    (hB3 := fun _ _ _ A₁ A₂ O₁ O₂ Q₁ Q₂ hS _ hW _ hu _ ha _ hθ hne _ _ _ _ hp hc hwall hside hin =>
      bounce_twins A₁ A₂ O₁ O₂ Q₁ Q₂ hS hW hu ha hθ hne hp hc hwall hside hin)
    (hD0 := same_room B w)
  have hall : ∀ᵐ x ∂J,
      (RaySampleGood hf hG F (N32_3Fin.seeds z) x ∧
        (World k (N32_1Fin.rays F (π/2) x) (N32_1Fin.rays F (-π/2) x) (N32_3Fin.seeds z) ∧
          N32_2Fin.Full (N32_1Fin.rays F (π/2) x) (N32_1Fin.rays F (-π/2) x) (N32_3Fin.seeds z) (N32_3Fin.ctr k x)
            (N32_3Fin.ctr k x).through)) ∧
      ((∀ e, BandRooms k z (wallData L R x) (ordinaryContour k x) e) ∧ w ∈ points ((sc k id x).openSide z .right)) ∧
      (∃ (own : ℝ → ℂ) (r₀ : ℝ), ∀ u ∈ N32_3Fin.seeds z, u ∈ points ((sl k z w L R x).window z) →
        ∃ s, ArmAt (sl k z w L R x) z (pth (N32_1Fin.rays F (π/2) x) u) own r₀ s ∧
          ExitLift (sl k z w L R x) z u (pth (N32_1Fin.rays F (π/2) x) u) s) ∧ x ∈ D0 ∧ x ∈ D2 := by
    filter_upwards [ae_mono hJle (ae_raySampleGood hf hG hF z), ae_mono hJle (N32_3Fin.good_ctr hf hF z),
      ae_mono hJle B.rooms, hJmem, Pc.armExit B hF w, hD0, hD2] with x h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩
  refine ⟨_, hall, fun x hx y hy hcode huns i j => ?_⟩
  obtain ⟨⟨Ax, -, Fx⟩, ⟨rx, wx⟩, ⟨ownx, r₀x, armx⟩, x0, x2⟩ := hx
  obtain ⟨⟨Ay, -, Fy⟩, -, ⟨owny, r₀y, army⟩, y0, y2⟩ := hy
  obtain ⟨hdom, hwin, hentry, hexit⟩ := code_chart hcode
  have hsame : SameOn k ((sl k z w L R x).window z) x y := k0 x x0 y y0 hcode huns
  set l := sl k z w L R x with hl
  obtain ⟨hat, -⟩ := room_facts (L := L) (R := R) (h := id) (w := w) rx wx
  obtain ⟨-, hopen, hconn⟩ := window_facts (k := k) hat z
  have hS : dyadicSeeds ⊤ ⊆ N32_3Fin.seeds z := N32_3Fin.dy_sub z
  -- the arms
  have arm : ∀ u ∈ N32_3Fin.seeds z, u ∈ points (l.window z) → ∃ s t,
      PastEq (pth (N32_1Fin.rays F (π/2) x) u) (pth (N32_1Fin.rays F (π/2) y) u) s t ∧
      ArmAt l z (pth (N32_1Fin.rays F (π/2) x) u) ownx r₀x s ∧
      ArmAt (sl k z w L R y) z (pth (N32_1Fin.rays F (π/2) y) u) owny r₀y t := by
    intro u hu huW
    obtain ⟨s, hs, hL⟩ := armx u hu huW
    obtain ⟨t, ht, hM⟩ := army u hu (hwin z ▸ huW)
    set X := pth (N32_1Fin.rays F (π/2) x) u with hX
    set Y := pth (N32_1Fin.rays F (π/2) y) u with hY
    have RX : N28_4Fin.Ridge X u := (Ax.world.nL u hu).ridge u
    have RY : N28_4Fin.Ridge Y u := (Ay.world.nL u hu).ridge u
    have hXu : ∀ r, X r ≠ u := fun r => (Ax.world.nL u hu).ne_seed r
    have key : ∃ t', PastEq X Y s t' := by
      set G : Set ℝ := {r | r ≤ s ∧ ∃ v, PastEq X Y r v} with hGdef
      have hGne : G.Nonempty := by
        obtain ⟨a, b, hab⟩ := near_seed Ax Ay hS hsame hu huW
        obtain ⟨v, hv⟩ := pastEq_mono hab (min_le_left a s)
        exact ⟨min a s, min_le_right _ _, v, hv⟩
      have hGb : BddAbove G := ⟨s, fun _ h => h.1⟩
      set T := sSup G with hT
      have hTs : T ≤ s := csSup_le hGne fun _ h => h.1
      have hlow : ∀ r < T, ∃ v, PastEq X Y r v := by
        intro r hr
        obtain ⟨a, ⟨-, v, hv⟩, hra⟩ := exists_lt_of_lt_csSup hGne hr
        exact pastEq_mono hv hra.le
      obtain ⟨tT, hTT⟩ := pastEq_sup RX.cont RY.cont RY.arc RX.bot hXu RY.top hlow
      rcases hTs.eq_or_lt with h | hlt
      · exact ⟨tT, h ▸ hTT⟩
      exfalso
      have hcl : X T ∈ closure (points (l.window z)) := hs.2.2.1 T hlt
      have hB : Beyond X Y T tT := by
        by_cases hin : X T ∈ points (l.window z)
        · exact inner_twins Ax Ay hS hsame hu hTT hin
        · exact k2 x x2 y y2 hcode huns u hu huW T tT hTT hcl hin ⟨(T + s) / 2, by linarith, hL.liftTo (by linarith)⟩
      obtain ⟨s', hs', t', -, hp⟩ := hB
      obtain ⟨v, hv⟩ := pastEq_mono hp (min_le_left s' s)
      have hmem : min s' s ∈ G := ⟨min_le_right _ _, v, hv⟩
      exact absurd (le_csSup hGb hmem) (not_le.2 (lt_min hs' hlt))
    obtain ⟨t', ht'⟩ := key
    have htt : t' = t := by
      obtain ⟨σ, hσ⟩ := ht'
      obtain ⟨β, bx, ⟨hβc, hβb, hbx, hbxu, hβ⟩, hβne, hβex⟩ := hL
      obtain ⟨γ, bY, ⟨hγc, hγb, hbY, hbYu, hγ⟩, hγne, hγex⟩ := hM
      have hinj : InjOn (fun a => Complex.exp a + z) (points l.dom) := by
        obtain ⟨q, -, hq⟩ := hat.1.2.1
        rw [hq]
        exact (rx .right).1.injOn.mono (connectedComponentIn_subset _ _)
      have hbb : bY = bx := by
        rw [← hdom] at hbY
        exact hinj hbY hbx (hbYu.trans hbxu.symm)
      rw [hbb] at hγb
      have hex : (sl k z w L R y).exit = l.exit := hexit.symm
      have agree : ∀ (m : ℝ) (hm : m ≤ s), (σ ⟨m, hm⟩ : ℝ) ≤ t → γ (σ ⟨m, hm⟩) = β m := fun m hm hmt =>
        lift_agree σ hσ hm hmt hβc hγc hβb hγb (fun r hr => (hβ r hr).1) fun r hr => (hγ r hr).1
      rcases lt_trichotomy t' t with hc | hc | hc
      · have h1 : (σ ⟨s, mem_Iic.2 (le_refl s)⟩ : ℝ) = t' := congrArg Subtype.val σ.map_top
        have h2 := agree s le_rfl (le_of_eq_of_le h1 hc.le)
        rw [h1] at h2
        exact absurd (by rw [h2, hβex, hex]) (hγne t' hc)
      · exact hc
      · set a := σ.symm ⟨t, hc.le⟩ with ha
        have has : (a : ℝ) < s := by
          have : σ a < σ ⊤ := by
            rw [ha, σ.apply_symm_apply, σ.map_top]; exact hc
          exact σ.lt_iff_lt.1 this
        have h1 : (σ ⟨(a : ℝ), has.le⟩ : ℝ) = t := by
          change (σ a : ℝ) = t
          rw [ha, σ.apply_symm_apply]
        have h2 := agree a has.le h1.le
        rw [h1] at h2
        exact absurd (by rw [← h2, hγex, hex]) (hβne a has)
    exact ⟨s, t, htt ▸ ht', hs, ht⟩
  -- the order
  have hlt : ∀ u ∈ N32_3Fin.seeds z, ∀ v ∈ N32_3Fin.seeds z, u ∈ points (l.window z) → v ∈ points (l.window z) →
      (Lt (N32_1Fin.rays F (π/2) x) u v ↔ Lt (N32_1Fin.rays F (π/2) y) u v) := by
    intro u hu v hv huW hvW
    obtain ⟨s, t, pv, hxv, hyv⟩ := arm v hv hvW
    obtain ⟨s', t', pu, hxu, hyu⟩ := arm u hu huW
    exact lt_of_arms Ax.world Ay.world hopen hconn hu hv huW hvW pv pu (hxu.2.1.trans hxv.2.1.symm)
      (hyu.2.1.trans hyv.2.1.symm) hxv.2.2.2 (fun r hr => by
        rw [hwin z]; exact hyv.2.2.2 r hr)
  unfold roomOrder
  rw [← hwin z]
  refine decide_eq_decide.2 (and_congr_right fun hi => and_congr_right fun hj => ?_)
  have hqi : q i ∈ N32_3Fin.seeds z := hS (hq ▸ mem_range_self i)
  have hqj : q j ∈ N32_3Fin.seeds z := hS (hq ▸ mem_range_self j)
  exact (Fx.thru.lt _ hqi _ hqj).symm.trans ((hlt _ hqi _ hqj hi hj).trans (Fy.thru.lt _ hqi _ hqj))

/-- E0. The field in the chart of the marked room is a measurable function of the field. -/
theorem aemeas_unsigned (B : RoomData k (plaw (sd k)) z id L R) (w : ℂ) :
    AEMeasurable (fun x => (sl k z w L R x).unsigned k z (wallSection k L id x)) (sJ k (plaw (sd k)) z w id) := by
  haveI := B.prob
  exact aemeasurable_room_unsigned k B.two B.four (plaw (sd k)) z w id L R B.left B.right
    (B.rooms.mono fun x hx => hx .right) _ Measure.restrict_le_self (ae_restrict_mem₀ (null_mark B w))

/-- `markedCode` with the rooms only: it does not use the order of the blocks. -/
theorem markedCode_rooms {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
    (L R : Ω → Ray) (B : RoomData k P z h L R) (w : ℂ) :
    Recovers (sJ k P z w h) (wallData L R) (fun x => (sl k z w L R x).chartCode) := by
  obtain ⟨hk, hu, hp, hl, hr, hg⟩ := B
  have hdP : AEMeasurable (wallData L R) P := markedWalls k P z h L R hk hu hp hl hr
  have hJP : sJ k P z w h ≤ P := Measure.restrict_le_self
  haveI := hp
  haveI : IsFiniteMeasure (sJ k P z w h) := by unfold sJ; infer_instance
  have hdJ : AEMeasurable (wallData L R) (sJ k P z w h) := hdP.mono_measure hJP
  have hgood : ∀ᵐ x ∂sJ k P z w h, WallLines k (wallData L R x) .right ∧
      InjOn Complex.exp ((incidentPair k (wallData L R x) .right).1.gapRegion
        (incidentPair k (wallData L R x) .right).2) := by
    refine ae_mono hJP ?_
    filter_upwards [markedLines k P z h L R hk hu hp hl hr, hg] with x h1 h2
    refine ⟨h1 .right, fun a ha b hb hab => (h2 .right).1.injOn ha hb ?_⟩
    change Complex.exp a + z = Complex.exp b + z
    rw [hab]
  have hsample : ∀ᵐ x ∂sJ k P z w h, SampleRay (wallData L R x).1 ∧ SampleRay (wallData L R x).2 :=
    ae_mono hJP (walls_sample k P z h L R (lt_trans two_pos hk) hu hp hl hr)
  obtain ⟨β, hβ, hβa⟩ :=
    markedSelect k (lt_trans two_pos hk) hu .right (w - z) (sJ k P z w h) (wallData L R) hdJ hsample hgood
  exact ⟨hdJ, β, hβ, hβa.mono fun x hx => hx.symm⟩

/-- The rooms of every sample: `cofinalBanks` then `bandRooms` (lead stage), which use the nodes below 34.4. -/
def RoomsStep : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray),
    2 < k → k < 4 → IsProbabilityMeasure P →
    ordinarySample P (.plane (period k)) k z (π/2) h L →
    ordinarySample P (.plane (period k)) k z (-π/2) h R →
    ∀ᵐ x ∂P, ∀ e, BandRooms k z (wallData L R x) (ordinaryContour k (h x)) e

theorem sph_standard : StandardBorelSpace Sph := by
  have : BorelSpace Sph := ⟨rfl⟩
  have : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable
  have : TopologicalSpace.MetrizableSpace Sph := inferInstance
  letI := TopologicalSpace.metrizableSpaceMetric Sph
  have : CompleteSpace Sph := complete_of_compact
  have : PolishSpace Sph := inferInstance
  infer_instance
/-- E2 on the canonical sample. -/
theorem order_canon (Pc : Pieces) (B : RoomData k (plaw (sd k)) z id L R) (q : ℕ → ℂ) (hq : range q = dyadicSeeds ⊤) (w : ℂ)
    (i j : ℕ) :
    Recovers (sJ k (plaw (sd k)) z w id)
      (fun x => ((sl k z w L R x).chartCode, (sl k z w L R x).unsigned k z (wallSection k L id x)))
      (fun x => roomOrder (sc k id x) ((sl k z w L R x).window z) q i j) := by
  have hf : flowing k := ⟨lt_trans (by norm_num) B.two, B.four⟩
  haveI := B.prob
  set J := sJ k (plaw (sd k)) z w id with hJ
  have hJle : J ≤ plaw (sd k) := Measure.restrict_le_self
  have hJfin : IsFiniteMeasure J := by rw [hJ]; unfold sJ; infer_instance
  obtain ⟨hdJ, β, hβ, hβa⟩ := markedCode_rooms k (plaw (sd k)) z id L R B w
  rw [← hJ] at hdJ hβa
  have hC : AEMeasurable (fun x => (sl k z w L R x).chartCode) J := (hβ.comp_aemeasurable hdJ).congr hβa
  have hU := aemeas_unsigned B w
  rw [← hJ] at hU
  have hGm := hC.prodMk hU
  -- the order is measurable
  have hmem : ∀ a : ℂ, MeasurableSet {d : Window | a ∈ (fun x => x + z) '' (Complex.exp '' points d)} := by
    intro a
    have e : {d : Window | a ∈ (fun x => x + z) '' (Complex.exp '' points d)} =
        ⋃ b ∈ {b : ℂ | Complex.exp b = a - z}, {d : Window | ({b} : Set ℂ) ⊆ points d} := by
      ext d
      simp only [mem_setOf_eq, mem_iUnion, singleton_subset_iff, exists_prop]
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
        exact ⟨b, by rw [← h]; ring, hb⟩
      · rintro ⟨b, h1, h2⟩
        exact ⟨_, ⟨b, h2, rfl⟩, by rw [h1]; ring⟩
    rw [e]
    refine MeasurableSet.biUnion ?_ fun b _ => measurableSet_window_contains isCompact_singleton
    rcases eq_or_ne (a - z) 0 with h0 | h0
    · have : {b : ℂ | Complex.exp b = a - z} = ∅ := by
        ext b; simp [h0, Complex.exp_ne_zero]
      rw [this]; exact countable_empty
    · refine (countable_range fun n : ℤ => Complex.log (a - z) + n * (2 * π * Complex.I)).mono fun b hb => ?_
      have hb' : Complex.exp b = Complex.exp (Complex.log (a - z)) := by rw [Complex.exp_log h0]; exact hb
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hb'
      exact ⟨n, hn.symm⟩
  have hdom : AEMeasurable (fun x => (sl k z w L R x).dom) J := measurable_fst.comp_aemeasurable hC
  have hwin : ∀ a : ℂ, NullMeasurableSet {x | a ∈ points ((sl k z w L R x).window z)} J := by
    intro a
    have e : {x | a ∈ points ((sl k z w L R x).window z)} =
        (fun x => (sl k z w L R x).dom) ⁻¹' {d : Window | a ∈ (fun x => x + z) '' (Complex.exp '' points d)} := by
      ext x
      have : points ((sl k z w L R x).window z) =
          (fun x => x + z) '' (Complex.exp '' points (sl k z w L R x).dom) :=
        ((Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ (sl k z w L R x).dom.isOpen)).interior_eq
      simp only [mem_setOf_eq, mem_preimage, this]
    rw [e]
    exact hdom.nullMeasurableSet_preimage (hmem a)
  obtain ⟨-, ⟨F, hF⟩, -⟩ := N28_4Fin.graph28_3 Pc.h27_5 Pc.h28_2 hf
  have hthr : ∀ a : ℂ, AEMeasurable (fun x => (sc k id x).through a) J := by
    intro a
    refine AEMeasurable.mono_measure ⟨fun x => N32_3Fin.fst a (N32_3Fin.ctr k x),
      (N32_3Fin.meas_fst a).comp (N32_3Fin.measurable_ctr hf), ?_⟩ hJle
    filter_upwards [N32_3Fin.good_ctr hf hF z] with x h1
    have h2 : N32_3Fin.ctr k x ∈ N32_3Fin.Gd := ⟨h1.2.area.1, h1.2.area.2.1⟩
    unfold N32_3Fin.fst
    rw [if_pos h2]
    rfl
  set E : PlaneField → Bool := fun x => roomOrder (sc k id x) ((sl k z w L R x).window z) q i j with hE
  have hEm : AEMeasurable E J := by
    have h1 : NullMeasurableSet {x | q i ∈ points ((sl k z w L R x).window z) ∧
        q j ∈ points ((sl k z w L R x).window z) ∧ (sc k id x).through (q i) < (sc k id x).through (q j)} J :=
      (hwin _).inter ((hwin _).inter (nullMeasurableSet_lt (hthr _) (hthr _)))
    have h2 : Measurable fun p : Prop => decide p := measurable_from_top
    have h3 : AEMeasurable (fun x => if q i ∈ points ((sl k z w L R x).window z) ∧
        q j ∈ points ((sl k z w L R x).window z) ∧ (sc k id x).through (q i) < (sc k id x).through (q j)
        then true else false) J := by
      have h4 : AEMeasurable ({x | q i ∈ points ((sl k z w L R x).window z) ∧
          q j ∈ points ((sl k z w L R x).window z) ∧ (sc k id x).through (q i) < (sc k id x).through (q j)}.indicator
          fun _ => (1:ℝ)) J := (aemeasurable_indicator_iff₀ h1).2 aemeasurable_const
      have h5 : Measurable fun r : ℝ => if r = 1 then true else false :=
        Measurable.ite (measurableSet_singleton 1) measurable_const measurable_const
      refine (h5.comp_aemeasurable h4).congr (Eventually.of_forall fun x => ?_)
      by_cases hx : q i ∈ points ((sl k z w L R x).window z) ∧
          q j ∈ points ((sl k z w L R x).window z) ∧ (sc k id x).through (q i) < (sc k id x).through (q j)
      · simp only [Function.comp_apply, indicator_apply, mem_setOf_eq, if_pos hx, if_true]
      · simp only [Function.comp_apply, indicator_apply, mem_setOf_eq, if_neg hx, zero_ne_one, if_false]
    refine h3.congr (Eventually.of_forall fun x => ?_)
    simp only [hE, roomOrder]
    split <;> simp_all
  -- a standard code of the pair
  haveI : Nonempty H := ⟨⟨Complex.I, show (0:ℝ) < Complex.I.im by simp⟩⟩
  set d : ℕ → Sph := fun n => pt (TopologicalSpace.denseSeq H n : ℂ) with hd
  have h7 : range d ⊆ closure half := by
    rintro _ ⟨n, rfl⟩
    exact subset_closure (mem_image_of_mem pt (TopologicalSpace.denseSeq H n).2)
  have h4 : closure half ⊆ closure (range d) := by
    have h5 : H ⊆ closure (range fun n => (TopologicalSpace.denseSeq H n : ℂ)) := by
      intro a ha
      have h5 := TopologicalSpace.denseRange_denseSeq H ⟨a, ha⟩
      have h6 := image_closure_subset_closure_image (continuous_subtype_val) (mem_image_of_mem Subtype.val h5)
      rwa [← range_comp] at h6
    refine closure_minimal ?_ isClosed_closure
    refine (image_mono h5).trans ((image_closure_subset_closure_image OnePoint.continuous_coe).trans ?_)
    rw [← range_comp]
    rfl
  set code : RoomCode × Fld hWin → (N2_3.DiskIdx → Bool) × (ℕ → Sph) × ℝ × Fld hWin :=
    fun c => (N2_3.wcode c.1.1, fun n => c.1.2.1 (d n), c.1.2.2, c.2) with hcode
  have hcm : Measurable code := by
    refine (N2_3.measurable_wcode.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_pi_iff.2 fun n => ?_).prodMk ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
        measurable_snd))
    exact (measurable_pi_apply (d n)).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  haveI : StandardBorelSpace (Fld hWin) := LQGMetric.standardBorelSpace_distOn hWin
  haveI := sph_standard
  set G : PlaneField → RoomCode × Fld hWin := fun x =>
    ((sl k z w L R x).chartCode, (sl k z w L R x).unsigned k z (wallSection k L id x)) with hGdef
  set g := fun x => code (G x) with hgdef
  have hgr : Recovers J G g := ⟨hGm, code, hcm, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨D, hD, key⟩ := room_twins Pc B q hq w
  rw [← hJ] at hD
  have hgood : ∀ᵐ x ∂J, x ∈ D ∧ (sl k z w L R x).valid := by
    have hJmem : ∀ᵐ x ∂J, w ∈ points ((sc k id x).openSide z .right) := ae_restrict_mem₀ (null_mark B w)
    filter_upwards [hD, hJmem, ae_mono hJle B.rooms] with x h1 h2 h3
    exact ⟨h1, (window_facts (k := k) (room_facts (L := L) (R := R) (h := id) (w := w) h3 h2).1 z).1⟩
  have hdet : ∀ x ∈ {x | x ∈ D ∧ (sl k z w L R x).valid}, ∀ y ∈ {x | x ∈ D ∧ (sl k z w L R x).valid},
      g x = g y → E x = E y := by
    intro x hx y hy hxy
    have h1 : (sl k z w L R x).dom = (sl k z w L R y).dom := by
      have := congrArg (fun c => N2_3.wdec c.1) hxy
      simpa [hgdef, hcode, hGdef, N2_3.wdec_wcode, Lens.chartCode] using this
    have h2 : ∀ a ∈ closure half, (sl k z w L R x).chart a = (sl k z w L R y).chart a := by
      have h3 : EqOn (fun a => (sl k z w L R x).chart a) (fun a => (sl k z w L R y).chart a) (range d) := by
        rintro _ ⟨n, rfl⟩
        have := congrFun (congrArg (fun c => c.2.1) hxy) n
        have hdn : d n ∈ closure half := h7 (mem_range_self n)
        simpa [hgdef, hcode, hGdef, Lens.chartCode, hdn] using this
      intro a ha
      exact h3.of_subset_closure (hx.2.2.2.1.mono Subset.rfl) (hy.2.2.2.1) h7 h4 ha
    have h8 : (sl k z w L R x).chartCode = (sl k z w L R y).chartCode := by
      refine Prod.ext h1 (Prod.ext (funext fun a => ?_) ?_)
      · show (if a ∈ closure half then _ else pole) = if a ∈ closure half then _ else pole
        by_cases ha : a ∈ closure half
        · rw [if_pos ha, if_pos ha, h2 a ha]
        · rw [if_neg ha, if_neg ha]
      · exact congrArg (fun c => c.2.2.1) hxy
    have h9 : (sl k z w L R x).unsigned k z (wallSection k L id x) =
        (sl k z w L R y).unsigned k z (wallSection k L id y) := congrArg (fun c => c.2.2.2) hxy
    exact key x hx.1 y hy.1 h8 h9 i j
  have := read_of_twins (S := (N2_3.DiskIdx → Bool) × (ℕ → Sph) × ℝ × Fld hWin) J G g hgr E hEm _ hgood hdet
  exact this

/-- E2. THE REPLACEMENT of `order_room` and `joint_law`, from the canonical sample to a general one. -/
theorem order_read (Pc : Pieces) (hrooms : RoomsStep) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {z w : ℂ}
    {h : Ω → PlaneField} {L R : Ω → Ray}
    (B : BandData k P z w h L R) (q : ℕ → ℂ) (hq : range q = dyadicSeeds ⊤) (i j : ℕ) :
    Recovers (sJ k P z w h)
      (fun x => ((sl k z w L R x).chartCode, (sl k z w L R x).unsigned k z (wallSection k L h x)))
      (fun x => roomOrder (sc k h x) ((sl k z w L R x).window z) q i j) := by
  have hk : flowing k := ⟨lt_trans (by norm_num) B.two, B.four⟩
  obtain ⟨-, ⟨F, hF⟩, -⟩ := N28_4Fin.graph28_3 Pc.h27_5 Pc.h28_2 hk
  obtain ⟨L₀, -, hL, hLe⟩ := N28_4Fin.exists_sample (N28_4Fin.good hk) hF z (π / 2)
  obtain ⟨R₀, -, hR, hRe⟩ := N28_4Fin.exists_sample (N28_4Fin.good hk) hF z (-π / 2)
  have hP := N28_4Fin.isProb_plaw (N28_4Fin.good hk)
  have hb : (Background.plane (sd k).r).fits (sd k) := N28_4Fin.fits_plane hk
  have smp : ∀ {θ : ℝ} {A : PlaneField → Ray}, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) z θ id A →
      ordinarySample (plaw (sd k)) (.plane (period k)) k z θ id A := by
    intro θ A hA
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k z θ id A := ⟨hb, N32_3Fin.id_law k, hA⟩
    rw [N29_11Fin.sd_r hk] at this
    exact this
  have hl : ordinarySample P (.plane (sd k).r) k z (π / 2) h L := by rw [N29_11Fin.sd_r hk]; exact B.left
  have hr : ordinarySample P (.plane (sd k).r) k z (-π / 2) h R := by rw [N29_11Fin.sd_r hk]; exact B.right
  have hh : HasLawOn P h (plaw (sd k)) := hl.2.1
  have eL : ∀ᵐ x ∂P, L₀ (h x) = L x := (N28_4Fin.sample_eq hF hLe hh hl.2.2).mono fun _ h => h.symm
  have eR : ∀ᵐ x ∂P, R₀ (h x) = R x := (N28_4Fin.sample_eq hF hRe hh hr.2.2).mono fun _ h => h.symm
  have B₀ : RoomData k (plaw (sd k)) z id L₀ R₀ :=
    ⟨B.two, B.four, hP, smp hL, smp hR,
      hrooms k (plaw (sd k)) z id L₀ R₀ B.two B.four hP (smp hL) (smp hR)⟩
  have hc := order_canon Pc B₀ q hq w i j
  set J := sJ k P z w h with hJ
  set J₀ := Measure.map h J with hJ₀
  have hhJ : AEMeasurable h J := hh.1.mono_measure Measure.restrict_le_self
  have hle : J₀ ≤ sJ k (plaw (sd k)) z w id := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [hJ₀, Measure.map_apply_of_aemeasurable hhJ hA, hJ]
    unfold sJ
    rw [Measure.restrict_apply hA, Measure.restrict_apply₀ ((hh.1.nullMeasurableSet_preimage hA).mono_ac
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))]
    have h1 : h ⁻¹' A ∩ {x | w ∈ points ((sc k h x).openSide z .right)} =
        h ⁻¹' (A ∩ {x | w ∈ points ((sc k id x).openSide z .right)}) := rfl
    rw [h1]
    have h2 := Measure.le_map_apply hh.1 (A ∩ {x | w ∈ points ((sc k id x).openSide z .right)})
    rwa [hh.2] at h2
  obtain ⟨hGm, f, hf, hfe⟩ := hc
  have hfe' := ae_mono hle hfe
  have hG0 := hGm.mono_measure hle
  have heq : ∀ᵐ x ∂J, ((sl k z w L R x).chartCode, (sl k z w L R x).unsigned k z (wallSection k L h x)) =
      ((sl k z w L₀ R₀ (h x)).chartCode,
        (sl k z w L₀ R₀ (h x)).unsigned k z (wallSection k L₀ id (h x))) ∧
      roomOrder (sc k h x) ((sl k z w L R x).window z) q i j =
        roomOrder (sc k id (h x)) ((sl k z w L₀ R₀ (h x)).window z) q i j := by
    refine ae_mono (Measure.restrict_le_self (μ := P)) ?_
    filter_upwards [eL, eR] with x h1 h2
    have e1 : sl k z w L R x = sl k z w L₀ R₀ (h x) := by
      unfold sl wallData; rw [h1, h2]
    have e2 : wallSection k L h x = wallSection k L₀ id (h x) := by
      unfold wallSection; rw [h1]; rfl
    rw [e1, e2]
    exact ⟨rfl, rfl⟩
  have hGc := hG0.comp_aemeasurable hhJ
  refine ⟨hGc.congr (heq.mono fun x hx => hx.1.symm), f, hf, ?_⟩
  filter_upwards [heq, ae_of_ae_map hhJ hfe'] with x h1 h2
  rw [h1.1, h1.2]
  exact h2

/-! ### The traversal (proved, `Lib/N34_4BandTraversal` of s4) and the claim -/

section Claim

variable {k : ℝ} {P : Measure Ω} {z w : ℂ} {h : Ω → PlaneField} {L R : Ω → Ray}

/-- Piece 1 (deterministic, a.e.). The traversal is determined by the chart code and the order of the seeds of the
room. Supplier: `N32_3FinCo` (`dy_time`, `vol_btw`, `through_eq` hold as they stand; `same_time`, `same_side` need
a base seed of the room in place of `z`: seeds between two seeds of the room are in the room, by the closed hit
interval of `orderedBlock` in `onDisks`), `Full` from `N32_3Fin.good_ae`, and `N34_4BandDense`. A curve is taken
modulo reparametrisation, so the area times are needed only up to the time of one base seed. -/
theorem traversal_of_order (S : BandData k P z w h L R) (q : ℕ → ℂ) (hq : range q = dyadicSeeds ⊤) :
    Recovers (sJ k P z w h)
      (fun x => ((sl k z w L R x).chartCode,
        fun i j => roomOrder (sc k h x) ((sl k z w L R x).window z) q i j))
      (fun x => (sl k z w L R x).traversalOf z ((sc k h x).side z .right)) := by
  have h := bandTraversal k P z w h L R (@N32_2Fin.n32_2) (@N32_3Fin.n32_3) S.two S.four S.prob S.left S.right
    S.disks S.code q hq
  exact h

/-- The frozen words of `bandReading`, given the rooms of every sample. -/
theorem bandReading (Pc : Pieces) (hrooms : RoomsStep) (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (hk : 2 < k) (hu : k < 4) (hp : IsProbabilityMeasure P)
    (hl : ordinarySample P (.plane (period k)) k z (π/2) h L)
    (hr : ordinarySample P (.plane (period k)) k z (-π/2) h R)
    (hg : ∀ᵐ x ∂P, ∀ e, (ordinaryContour k (h x)).onDisks k (wallData L R x) z e)
    (w : ℂ)
    (hb : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let B := fun x => (l x).chartCode
          Recovers J d B)
    (hn : let c := ordinaryContour k ∘ h
          let d := wallData L R
          let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
          let l := fun x => diskAt k (d x) .right (w-z)
          let F := fun x => (l x).unsigned k z (wallSection k L h x)
          Given J (fun x => (d x,(c x).side z .left,offDisk (l x) z (wallSection k L h x))) F
            (fun _ => (plainHeights (dual k)).law)) :
    let c := ordinaryContour k ∘ h
    let d := wallData L R
    let J := P.restrict {x | w ∈ points ((c x).openSide z .right)}
    let l := fun x => diskAt k (d x) .right (w-z)
    let B := fun x => (l x).chartCode
    let F := fun x => (l x).unsigned k z (wallSection k L h x)
    let T := fun x => (l x).traversalOf z ((c x).side z .right)
    Recovers J (fun x => (B x,F x)) T := by
  have S : BandData k P z w h L R := ⟨hk, hu, hp, hl, hr, hg, hb⟩
  show Recovers (sJ k P z w h) (fun x => ((sl k z w L R x).chartCode,
      (sl k z w L R x).unsigned k z (wallSection k L h x)))
    (fun x => (sl k z w L R x).traversalOf z ((sc k h x).side z .right))
  set J := sJ k P z w h with hJ
  have hJfin : IsFiniteMeasure J := by
    rw [hJ]; unfold sJ; infer_instance
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℂ, range q = dyadicSeeds ⊤ := by
    have hne : (dyadicSeeds ⊤).Nonempty := ⟨0, trivial, 0, 0, 0, by simp⟩
    have hco : (dyadicSeeds ⊤).Countable := by
      refine (countable_range fun p : ℕ × ℤ × ℤ => ((p.2.1 : ℂ) + p.2.2 * Complex.I) / 2 ^ p.1).mono ?_
      rintro y ⟨-, j, a, b, rfl⟩
      exact ⟨(j, a, b), rfl⟩
    obtain ⟨q, hq⟩ := hco.exists_eq_range hne
    exact ⟨q, hq.symm⟩
  have horder : ∀ i j, Recovers J
      (fun x => ((sl k z w L R x).chartCode, (sl k z w L R x).unsigned k z (wallSection k L h x)))
      (fun x => roomOrder (sc k h x) ((sl k z w L R x).window z) q i j) := fun i j => order_read Pc hrooms S q hq i j
  -- the whole order, then the traversal
  have hBF := (horder 0 0).1
  choose f hfm hfe using fun i j => (horder i j).2
  obtain ⟨-, g, hgm, hge⟩ := traversal_of_order S q hq
  rw [← hJ] at hge
  refine ⟨hBF, fun p => g (p.1, fun i j => f i j p), ?_, ?_⟩
  · exact hgm.comp (measurable_fst.prodMk
      (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => hfm i j))
  · have hall : ∀ᵐ x ∂J, ∀ i j, f i j ((sl k z w L R x).chartCode,
        (sl k z w L R x).unsigned k z (wallSection k L h x)) =
        roomOrder (sc k h x) ((sl k z w L R x).window z) q i j := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact fun j => hfe i j
    filter_upwards [hall, hge] with x h1 h2
    have h3 : (fun i j => f i j ((sl k z w L R x).chartCode,
        (sl k z w L R x).unsigned k z (wallSection k L h x))) =
        fun i j => roomOrder (sc k h x) ((sl k z w L R x).window z) q i j := by
      funext i j; exact h1 i j
    show g (_, _) = _
    rw [h3]
    exact h2

end Claim

/-- The reading step of node 34.4, from the pieces that are open and the rooms of every sample. -/
theorem bandReadingStep_of (Pc : Pieces) (hrooms : RoomsStep) : BandReadingStep :=
  fun k P z h L R hk hu hp hl hr hg w hb hn => bandReading Pc hrooms k P z h L R hk hu hp hl hr hg w hb hn

end IGBlueprint.Lib.N34_4
