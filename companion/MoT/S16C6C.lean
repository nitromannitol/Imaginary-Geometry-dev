import MoT.S16C6A
import MoT.S16C7
import MoT.S15O1
import MoT.S16C3BA

/-!
# 16.C6a, part B: two samples with the same chain, deterministic

`Nice γ q d`: what is used of a sample `q` with its list `d` of pieces. `same_sphere`: two nice samples whose lists give the same chain of beads differ by a
chart `z ↦ a z`. Text: `paper/parts/22-zip.tex`, 863 to 876.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S16C6

/-- What is used of a sample and its list of pieces. -/
structure Nice (γ : ℝ) (q : Dec ⊤ 1) (d : CutData) : Prop where
  cut : IsSlitCut γ q d
  geo : Sk16.SlitGeometry (q.2 0) d
  len : Sk16.SlitLengths γ d
  shores : shoreLen γ d .left = shoreLen γ d .right
  scales : ∀ m, (d.out m).isSome → Scales γ (fieldAt d.out m)

namespace Nice

variable {γ : ℝ} {q : Dec ⊤ 1} {d : CutData} (h : Nice γ q d)
include h

theorem shore (s : Side) : shoreLen γ d s = shoreLen γ d .left := by
  cases s
  · rfl
  · exact h.shores.symm

/-- The field in the list is the field of the sample, read in the chart. -/
theorem field {m : ℕ} (hm : (d.out m).isSome) : fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) q.1 := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, k, c, hr, -, e⟩ := h.cut.1 m l' g hg
  obtain ⟨-, h1⟩ := S13C0.single_eq hr
  have h2 : k = q.1 := by rw [h1]
  rw [← h2, ← e]
  simp [fieldAt, hg]

theorem no_pole {m : ℕ} (hm : (d.out m).isSome) : pole ∉ (d.piece m).U := fun hp =>
  S16C7.comp_sub (Sk16.piece_comp h.cut h.geo hm) hp (Sk16.pole_mem_trace h.geo)

theorem conf {m : ℕ} (hm : (d.out m).isSome) : Conf (localCoord (d.piece m).F) hWin ⊤ :=
  have h1 := S05M7.chart_facts (Sk16.piece_ext h.cut hm).1 (h.no_pole hm)
  ⟨h1.2.1, h1.2.2.injOn, fun _ _ => trivial⟩

theorem time {m : ℕ} (hm : (d.out m).isSome) (s : Side) {x : ℝ} (hx : 0 < x) : (d.piece m).u s x ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨-, h1, h2, h3⟩ := Sk16.piece_run h.cut hm s hx
  exact ⟨h2.trans_lt h1.1, h1.2.trans_le h3⟩

end Nice

variable {γ : ℝ} {q q' : Dec ⊤ 1} {d d' : CutData}

/-- **The second sample is a competitor for the first, in the clock of the first**, and so it is the first one in another chart. -/
theorem compare (h : Nice γ q d) (h' : Nice γ q' d') (hr : LocRem {0}ᶜ (q.2 0).finiteTrace)
    (e : {m // (d.out m).isSome} ≃ {m // (d'.out m).isSome}) {a : {m // (d.out m).isSome} → ℝ} (ha : ∀ m, 0 < a m)
    (hf : ∀ m, fieldAt d'.out (e m) = chg γ hWin (mulChart (a m)) (fieldAt d.out m))
    (hl : ∀ m m' : {m // (d.out m).isSome}, lab d.out m < lab d.out m' ↔ lab d'.out (e m) < lab d'.out (e m')) :
    ∃ b : ℂ, b ≠ 0 ∧ q'.2 0 = (q.2 0).map (S16RB.mul b) ∧
      ∀ m : {m // (d.out m).isSome}, ∀ z ∈ half, (d'.piece (e m)).F (S16RB.mul ((a m)⁻¹ : ℝ) z) = S16RB.mul b ((d.piece m).F z) := by
  obtain ⟨φ, hφ, hφt⟩ := exists_clock (h.len.clock .left) (h'.len.clock .left)
  have hrun : ContinuousOn (q'.2 0).run (Icc 0 1) := Lib.N1_2.continuousOn_run _
  -- the clock carries the times of the bank points
  have htime : ∀ (m : {m // (d.out m).isSome}) (s : Side) (x : ℝ), 0 < x →
      φ ((d.piece m).u s x) = (d'.piece (e m)).u s ((a m)⁻¹ * x) := fun m s x hx => by
    have hx' : 0 < (a m)⁻¹ * x := mul_pos (inv_pos.2 (ha m)) hx
    refine hφt _ (h.time m.2 s hx) _ (h'.time (e m).2 s hx') ?_
    rw [← h.shore s, ← h'.shore s, h.len.read s m x m.2 hx, h'.len.read s (e m) _ (e m).2 hx']
    exact bankPos_same e ha hf hl (fun m => h.scales m m.2) s m x
  let G : ℕ → SphereMap := fun m => if hm : (d.out m).isSome then
    (d'.piece (e ⟨m, hm⟩)).F ∘ S16RB.mul ((a ⟨m, hm⟩)⁻¹ : ℝ) else id
  have hG : ∀ m : {m // (d.out m).isSome}, G m = (d'.piece (e m)).F ∘ S16RB.mul ((a m)⁻¹ : ℝ) := fun m => dite_eq_left m.2
  have hE : ∀ m : {m // (d.out m).isSome}, Extended (G m) half (d'.piece (e m)).U := fun m => by
    rw [hG m]; exact unif_dil (Sk16.piece_ext h'.cut (e m).2) (inv_pos.2 (ha m))
  have himg : ((q'.2 0).run ∘ φ) '' unitInterval = (q'.2 0).trace := by
    rw [image_comp, hφ.surj.image_eq_of_mapsTo hφ.maps]; rfl
  have hC : ConeCompetitor d ((q'.2 0).run ∘ φ) G := by
    refine ⟨hrun.comp hφ.cont hφ.maps, ?_, ?_, fun m hm => ?_, fun m m' hm hm' hmm => ?_, Ioo 0 1, Subset.rfl, subset_closure,
      fun s m x hm hx _ => ?_⟩
    · show (q'.2 0).run (φ 0) = _
      rw [hφ.zero]; exact ((h'.geo.ends 0 unitInterval.zero_mem).1).2 rfl
    · show (q'.2 0).run (φ 1) = _
      rw [hφ.one]; exact ((h'.geo.ends 1 unitInterval.one_mem).2).2 rfl
    · rw [himg]
      exact ⟨_, Sk16.piece_comp h'.cut h'.geo (e ⟨m, hm⟩).2, (hE ⟨m, hm⟩).1⟩
    · have h1 := (hE ⟨m, hm⟩).1.2.2.1.image_eq
      have h2 := (hE ⟨m', hm'⟩).1.2.2.1.image_eq
      have h3 : (d'.piece (e ⟨m, hm⟩)).U = (d'.piece (e ⟨m', hm'⟩)).U := h1.symm.trans (hmm.trans h2)
      have h4 := h'.cut.2.1 _ _ (e ⟨m, hm⟩).2 (e ⟨m', hm'⟩).2
        (by rw [(Sk16.piece_of h'.cut (e ⟨m, hm⟩).2).2, (Sk16.piece_of h'.cut (e ⟨m', hm'⟩).2).2]) h3
      exact congrArg Subtype.val (e.injective (Subtype.ext h4))
    · have h1 : Tendsto (G m) (𝓝[half] realPt (s.sign * x)) (𝓝 (G m (realPt (s.sign * x)))) :=
        ((hE ⟨m, hm⟩).2 _ (Lib.N4_5B.realPt_mem_frontier _).1).mono_left (nhdsWithin_mono _ subset_closure)
      have h2 : G m (realPt (s.sign * x)) = (q'.2 0).run (φ ((d.piece m).u s x)) := by
        rw [htime ⟨m, hm⟩ s x hx, hG ⟨m, hm⟩, Function.comp_apply, S16RB.mul_real, mul_left_comm]
        exact (Sk16.piece_run h'.cut (e ⟨m, hm⟩).2 s (mul_pos (inv_pos.2 (ha _)) hx)).1
      rwa [h2] at h1
  obtain ⟨b, hb, h1, h2⟩ := S16C7.uniqueness h.cut h.geo hr hC
  refine ⟨b, hb, ?_, fun m z hz => ?_⟩
  · rw [← Lib.N62_7Fin.ofFun_run (q'.2 0)]
    exact (Lib.N62_7Fin.ofFun_reparam (f := S16RB.mul b ∘ (q.2 0).run) hrun hφ h1).symm
  · have h3 := h2 m m.2 hz
    rw [hG m] at h3
    exact h3

/-- **Two nice samples with the same chain are the same sphere with curve.** -/
theorem same_sphere (h : Nice γ q d) (h' : Nice γ q' d') (hr : LocRem {0}ᶜ (q.2 0).finiteTrace)
    (hS : S15O1.IsThin ⊤ (q'.2 0).finiteTrace) (hN : ∀ b : ℂ, b ≠ 0 → NegSobolev (1 / 8) (chg γ ⊤ (mulChart b) q.1))
    (hN' : NegSobolev (1 / 8) q'.1) (hc : plainBeads γ d.out = plainBeads γ d'.out) : DSphere.mk γ q = DSphere.mk γ q' := by
  obtain ⟨e, hf, hl⟩ := S16C3B.sameBeads hc
  choose a ha hf using hf
  obtain ⟨b, hb, h1, h2⟩ := compare h h' hr e ha hf hl
  have hb' : b⁻¹ ≠ 0 := inv_ne_zero hb
  refine (DSphere.mk_eq_iff γ q q').2 ⟨b⁻¹, hb', Prod.ext ?_ (funext fun i => ?_)⟩
  · show q'.1 = chg γ ⊤ (mulChart b⁻¹) q.1
    -- in every chart of the second sample the two fields agree
    have key : ∀ m : {m // (d.out m).isSome}, chg γ hWin (localCoord (d'.piece (e m)).F) q'.1 =
        chg γ hWin (localCoord (d'.piece (e m)).F) (chg γ ⊤ (mulChart b⁻¹) q.1) := fun m => by
      rw [← h'.field (e m).2, hf m, h.field m.2, chg_comp γ (h.conf m.2) (conf_mul_half (ha m)),
        chg_comp γ (conf_mul_plane hb') (h'.conf (e m).2)]
      refine S13C0.chg_congr q.1 fun z hz => ?_
      have hz' : pt ((a m : ℂ) * z) ∈ half := S13C0.pt_mem.2 ((conf_mul_half (ha m)).maps hz)
      have h3 := congrArg value (h2 m _ hz')
      rw [S16RB.value_mul, S16RB.mul_pt, Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (ha m).ne')] at h3
      show localCoord (d.piece m).F (a m * z) = b⁻¹ * localCoord (d'.piece (e m)).F z
      have h4 : localCoord (d'.piece (e m)).F z = b * localCoord (d.piece m).F (a m * z) := h3
      rw [h4, inv_mul_cancel_left₀ hb]
    refine S15O1.field_unique hS (hN _ hb') hN' (ext_local fun z hz => ?_)
    have hzS : z ∉ (q'.2 0).finiteTrace := (interior_subset hz : z ∈ points ⊤ \ _).2
    obtain ⟨m', ⟨hm', hU⟩, -⟩ := h'.geo.comps _ ⟨pt z, hzS, rfl⟩
    obtain ⟨m, hm⟩ := e.surjective ⟨m', hm'⟩
    have hm1 : m' = e m := by rw [hm]
    subst hm1
    have hext := Sk16.piece_ext h'.cut (e m).2
    have hop : IsOpen (pt ⁻¹' (d'.piece (e m)).U) := hext.1.2.1.1.preimage OnePoint.continuous_coe
    have hpts : points (win (pt ⁻¹' (d'.piece (e m)).U)) = pt ⁻¹' (d'.piece (e m)).U := hop.interior_eq
    have hle : win (pt ⁻¹' (d'.piece (e m)).U) ≤ win (points ⊤ \ (q'.2 0).finiteTrace) := by
      refine interior_mono fun w hw => ⟨trivial, ?_⟩
      exact S16C7.comp_sub (Sk16.piece_comp h'.cut h'.geo (e m).2) hw
    refine ⟨win (pt ⁻¹' (d'.piece (e m)).U), hle, ?_, ?_⟩
    · rw [hpts]
      show pt z ∈ (d'.piece (e m)).U
      rw [hU]; exact mem_connectedComponentIn hzS
    · rw [S03S2.rest_rest hle le_top, S03S2.rest_rest hle le_top]
      refine rest_of_chart (h'.conf (e m).2) ?_ (key m)
      rw [hpts]
      exact (S05M7.chart_facts hext.1 (h'.no_pole (e m).2)).2.2.image_eq
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    show q'.2 0 = (q.2 0).map (atInfinity (mulChart (b⁻¹)⁻¹))
    rw [inv_inv]; exact h1

end MoT.S16C6
