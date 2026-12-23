import IGBlueprint.Lib.N57_2FinLoc
import IGBlueprint.Lib.N47_2FinLawFit

/-!
# Node 57.2: the data of a cell go over

`cell_tr`: **valid data of a late disk of the plain band give valid data of its image in the band of the rooted path**, with the same steps and, up to a
dilation, the same field.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N49_1Fin (Cu)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N47_2FinLaw (pair_dil dil_mem dil_memH isOpen_H cl_iff)
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

local notation "I" => unitInterval

theorem dil_pt (a : ℝ) (z : ℂ) : dilation a (pt z) = pt (a * z) := rfl

theorem clH_half {z : ℂ} (h : z ∈ closure H) : pt z ∈ closure half := N9_4Fin.mem_shut.2 (cl_iff.1 h)

theorem pair_congr {U : Set ℂ} {f g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} (h : PairLift U f L) (e : EqOn f g U) : PairLift U g L :=
  ⟨h.1, fun z hz w hw hzw => by rw [← e hz, ← e hw]; exact h.2 z hz w hw hzw⟩

/-- The fibres of the cover are countable. -/
theorem cov_count (v : ℂ) (p : Sph) : {x : Sph | coverDisk v x = p}.Countable := by
  have h1 : {x : Sph | coverDisk v x = p} ⊆ {pt 0} ∪ wp '' {w : ℂ | cis (2 * v.arg) * Complex.exp (Complex.I * w) = value p} := fun x hx => by
    by_cases h0 : x = pt 0
    · exact Or.inl h0
    · refine Or.inr ⟨wc x, ?_, wp_wc h0⟩
      have h2 : coverDisk v (wp (wc x)) = p := by rw [wp_wc h0]; exact hx
      rw [cover_wp] at h2
      show _ = value p; rw [← h2]; rfl
  refine Countable.mono h1 ((countable_singleton _).union (Countable.image ?_ _))
  by_cases hn : ∃ w₀ : ℂ, cis (2 * v.arg) * Complex.exp (Complex.I * w₀) = value p
  · obtain ⟨w₀, h0⟩ := hn
    refine (countable_range fun n : ℤ => w₀ + n * (2 * π)).mono fun w hw => ?_
    have h2 : cis (2 * v.arg) * Complex.exp (Complex.I * w) = value p := hw
    rw [← h0] at h2
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (N60_2Fin.cis_ne _) h2)
    refine ⟨n, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    simp only; rw [hn]; ring
  · push Not at hn
    refine countable_empty.mono fun w hw => hn w hw

theorem chart_count {v : ℂ} (hv : v ∈ H) {d : RoundCell} (hi : InjOn d.f (closure half)) (p : Sph) :
    {x : ℝ | (d.projected v).chart v (realPt x) = p}.Countable := by
  have hT : Function.Injective (toOut v) := fun a b h => N36_2Fin.inj_toHalf hv (by
    have := congrArg exchange h
    unfold toOut at this
    simp only [Function.comp_apply] at this
    rwa [N3_2.exchange_exchange, N3_2.exchange_exchange] at this)
  by_cases hp : ∃ q, toOut v q = p
  · obtain ⟨q, rfl⟩ := hp
    have h1 : {x : ℝ | (d.projected v).chart v (realPt x) = toOut v q} ⊆ (fun x : ℝ => d.f (realPt x)) ⁻¹' {x | coverDisk v x = q} := fun x hx => hT hx
    refine ((cov_count v q).preimage_of_injOn ?_).mono h1
    intro x _ y _ e
    have h2 := hi (real_cl x) (real_cl y) e
    exact Complex.ofReal_injective (OnePoint.coe_injective h2)
  · push Not at hp
    exact countable_empty.mono fun x hx => hp _ hx

/-- A chart of a disk of the band in the half-plane. -/
structure Dch (B : BankPair) (C : Chamber) (f : SphereMap) (F : ℂ → ℂ) : Prop where
  inj : InjOn f (closure half)
  up : MapsTo f half half
  cont : ContinuousOn F (closure H)
  diff : DifferentiableOn ℂ F H
  eq : ∀ z ∈ closure H, f (pt z) = pt (F z)
  mem : ∀ z ∈ closure H, F z ∈ Vb B

variable {c : OneCut} {Z Z' B : BankPair} {C : Chamber}

theorem Loc.dch (h : Loc c Z Z' B) (hC : C ∈ B.disks) {f : SphereMap} (hf : Z'.fits C f) : Dch B C f (localCoord f) := by
  obtain ⟨hU, h0⟩ := h.disk C hC
  have hfr := N38_1Fin.frontier_strip hf.1
  have hcl : ∀ z ∈ closure H, f (pt z) ∈ closure C.U := fun z hz => by rw [hfr.2.1]; exact ⟨_, clH_half hz, rfl⟩
  have hm : ∀ z ∈ closure H, localCoord f z ∈ Vb B ∧ pt (localCoord f z) = f (pt z) := fun z hz =>
    h.mem (disk_closed hC (hcl z hz)) fun e => h0 (e ▸ hcl z hz)
  refine ⟨hf.1.2, fun x hx => hU (hf.1.1.1.1.2.2.1.mapsTo hx), fun z hz => ?_, ?_, fun z hz => (hm z hz).2.symm, fun z hz => (hm z hz).1⟩
  · have h1 : ContinuousWithinAt (fun z => f (pt z)) (closure H) z :=
      ContinuousWithinAt.comp (g := f) (f := pt) (t := closure half) (hf.1.1.1.2 _ (clH_half hz)) OnePoint.continuous_coe.continuousWithinAt fun w hw => clH_half hw
    have h2 : ContinuousAt value (f (pt z)) := by rw [← (hm z hz).2]; exact N59_2Fin.continuousAt_value
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := fun z => f (pt z)) h2 h1
  · exact (N17_2Chart.conformal (fun hp => N17_2Comp.pole_not_mem_half (hU hp)) hf.1).1

/-- The data of the image cell. -/
def dTr (c : OneCut) (S : ℂ × ℂ → ℝ) (d' : RoundCell) (a : ℝ) : RoundCell :=
  ⟨Ph c.r.W c.t ∘ d'.f ∘ dilation a, fun x y => d'.turn (a * x) (a * y) + sgp c.r.W c.t S (localCoord d'.f (a * x)) (localCoord d'.f (a * y)), d'.b⟩

section Turn

variable {S : ℂ × ℂ → ℝ} {d' : RoundCell} {a : ℝ}

theorem dTr_coord (h : Loc c Z Z' B) (D : Dch B C d'.f (localCoord d'.f)) (ha : 0 < a) :
    ∀ z ∈ closure H, localCoord (dTr c S d' a).f z = pz c.r.W c.t (localCoord d'.f (a * z)) ∧ (dTr c S d' a).f (pt z) = pt (pz c.r.W c.t (localCoord d'.f (a * z))) :=
  fun z hz => by
  have h1 := D.mem _ (dil_mem ha hz)
  have h2 : (dTr c S d' a).f (pt z) = pt (pz c.r.W c.t (localCoord d'.f (a * z))) := by
    show Ph c.r.W c.t (d'.f (pt (a * z))) = _
    rw [D.eq _ (dil_mem ha hz), Ph_pt' h1.1 (h.dom.ph _ h1)]
  exact ⟨congrArg value h2, h2⟩

/-- **The secants of the image cell.** -/
theorem dTr_turn (h : Loc c Z Z' B) (hS : Sg c.r.W c.t S) (D : Dch B C d'.f (localCoord d'.f)) (ha : 0 < a)
    (hT : PairLift (closure H) (localCoord d'.f) d'.turn) : PairLift (closure H) (localCoord (dTr c S d' a).f) (dTr c S d' a).turn := by
  have h1 := pair_dil (g := fun z => localCoord d'.f (a * z)) ha hT fun z _ => rfl
  have h2 := N27_3Fin.pairLift_comp h1 (D.cont.comp (continuous_const.mul continuous_id).continuousOn fun z hz => dil_mem ha hz) (sgp_pair h.gen hS h.dom)
    fun z hz => D.mem _ (dil_mem ha hz)
  exact pair_congr h2 fun z hz => (dTr_coord h D ha z hz).1.symm

theorem Dch.injF (D : Dch B C d'.f (localCoord d'.f)) : InjOn (localCoord d'.f) (closure H) := fun z hz w hw e =>
  OnePoint.coe_injective (D.inj (clH_half hz) (clH_half hw) ((D.eq z hz).trans ((congrArg pt e).trans (D.eq w hw).symm)))

theorem Dch.mapsF (D : Dch B C d'.f (localCoord d'.f)) : MapsTo (localCoord d'.f) H H := fun z hz => by
  have h1 := D.up ⟨z, hz, rfl⟩
  rw [D.eq z (subset_closure hz)] at h1
  exact pt_half.1 h1

/-- **The angles of the image cell.** -/
theorem dTr_arg (h : Loc c Z Z' B) (hS : Sg c.r.W c.t S) (D : Dch B C d'.f (localCoord d'.f)) (ha : 0 < a)
    (hT : PairLift (closure H) (localCoord d'.f) d'.turn) :
    ∀ z ∈ H, (dTr c S d' a).arg z = d'.arg (a * z) + sg c.r.W c.t (localCoord d'.f (a * z)) := fun z hz => by
  have hz' := dil_memH ha hz
  have h1 := (turn_arg D.diff (D.injF.mono subset_closure) (N27_3Fin.pairLift_mono hT subset_closure)).2 _ hz'
  have h2 : Tendsto (fun w : ℂ => (a:ℂ) * w) (𝓝[≠] z) (𝓝[≠] (a * z)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw e
    exact hw (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') e)
  have hF : ContinuousAt (localCoord d'.f) (a * z) := (D.diff.differentiableAt (isOpen_H.mem_nhds hz')).continuousAt
  have h3 : Tendsto (fun w : ℂ => (localCoord d'.f (a * z), localCoord d'.f (a * w))) (𝓝[≠] z) (𝓝 (localCoord d'.f (a * z), localCoord d'.f (a * z))) :=
    Tendsto.prodMk_nhds tendsto_const_nhds (hF.tendsto.comp (h2.mono_right nhdsWithin_le_nhds))
  exact ((h1.comp h2).add ((sgp_cont h.gen hS (D.mapsF hz')).comp h3)).limUnder_eq

theorem proj_arg {d : RoundCell} (hd : DifferentiableOn ℂ (localCoord d.f) H) (hi : InjOn (localCoord d.f) H) (hT : PairLift (closure H) (localCoord d.f) d.turn)
    (v : ℂ) : ∀ z ∈ H, (d.projected v).arg z = d.arg z + coverArgument (localCoord d.f z) := fun z hz =>
  (((turn_arg hd hi (N27_3Fin.pairLift_mono hT subset_closure)).2 z hz).add tendsto_const_nhds).limUnder_eq

end Turn

end IGBlueprint.Lib.N57_2Fin
