import IGBlueprint.Lib.N44_1FinDefs
import IGBlueprint.Lib.N43_4FinRay
import IGBlueprint.Lib.N21_2FinFull
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N1_2Chart
import IGBlueprint.S26Inverse
import IGBlueprint.Lib.N15_1Simple

/-!
# Node 44.1: the rays from a dense family of seeds give the field

`rayStep`. The curve of a ray gives the codes of the ray: a code is the part of the curve up to the first exit from a
fixed window (`cut_unique`, `codes_eq`). Node 26.3 reads the field from the codes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint IGBlueprint.Lib.N43_1Fin IGBlueprint.Lib.N43_2Fin
open IGBlueprint.Lib.N43_3Fin (Whole ae_level_simple)

namespace RayAux

/-- The half-plane is a simply connected window. -/
theorem scDomain_hWin : scDomain hWin := by
  let f : SphereMap := fun x => x.elim pole fun z => pt (QuantumZipper.CA.cayleyInv z)
  have hf : ∀ z, f (pt z) = pt (QuantumZipper.CA.cayleyInv z) := fun _ => rfl
  have hn1 : ∀ w ∈ Metric.ball (0 : ℂ) 1, (1 : ℂ) - w ≠ 0 := fun w hw h1 => by
    rw [← sub_eq_zero.1 h1, mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  have hd : DifferentiableOn ℂ QuantumZipper.CA.cayleyInv (Metric.ball 0 1) := by
    intro w hw
    have := hn1 w hw
    unfold QuantumZipper.CA.cayleyInv
    exact (DifferentiableAt.div (by fun_prop) (by fun_prop) this).differentiableWithinAt
  have hb := HydroBdry.bijOn_cayleyInv
  refine ⟨f, SphereRiemann.isRegion_disc, N1_2.isRegion_half, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hb.mapsTo hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    exact congrArg pt (hb.injOn hz hw (OnePoint.coe_injective h))
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    exact ⟨pt w, ⟨w, hw, rfl⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 ?_).continuousWithinAt
    exact (OnePoint.continuous_coe.continuousAt).comp
      ((hd z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).continuousAt
  · intro z hz _
    obtain ⟨w, hw, h⟩ := hz
    obtain rfl : w = z := OnePoint.coe_injective h
    exact (hd w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)

theorem frozen26_3 : type_of% @IGBlueprint.n26_3 :=
  @IGBlueprint.n26_3

variable {k θ : ℝ} {b : Steps} {z : ℂ}

/-- The part `d` of a curve from `a` stops when it leaves the set `W`. -/
structure Cut (W : Set Sph) (a : Sph) (d : Curve) : Prop where
  out : d.finish ∉ W
  only : ∀ x ∈ d.trace, x ∉ W → x = a ∨ x = d.finish
  ne : d.finish ≠ a

theorem Cut.lt {W : Set Sph} {c : Curve} (hc : c.Simple) {t t' : ℝ} (ht : t ∈ unitInterval) (ht' : t' ∈ unitInterval)
    (h : Cut W c.start (c.part 0 t)) (h' : Cut W c.start (c.part 0 t')) : t' ≤ t := by
  by_contra hlt
  have hlt := not_le.1 hlt
  have e := N1_1J.part_finish c 0 t
  have e' := N1_1J.part_finish c 0 t'
  have h1 : (c.part 0 t).finish ∈ (c.part 0 t').trace := by
    rw [e, N15_1.trace_part c le_rfl ht'.1 ht'.2]; exact ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩
  rcases h'.only _ h1 h.out with h2 | h2
  · exact h.ne h2
  · rw [e, e'] at h2
    exact hlt.ne (hc ht ht' h2)

/-- Two such parts of one simple curve are equal. -/
theorem cut_unique {W : Set Sph} {c d d' : Curve} (hc : c.Simple) (hd : d.Prefix c) (hd' : d'.Prefix c)
    (h : Cut W c.start d) (h' : Cut W c.start d') : d = d' := by
  obtain ⟨t, ht, rfl⟩ := hd
  obtain ⟨t', ht', rfl⟩ := hd'
  rw [le_antisymm (Cut.lt hc ht' ht h' h) (Cut.lt hc ht ht' h h')]

/-- The translated window of the code `n`. -/
def exitW (z : ℂ) (n : ℕ) : Set Sph := {y | ∃ w ∈ points (exhauster (around hWin z) n), y = pt (w + z)}

theorem code_cut {h : HField} (hf : N28_2Fin.Fine (around hWin z) (halfRay k θ b z h))
    (hs : ∀ n, (Ray.code (around hWin z) (halfRay k θ b z h) n).Simple) (n : ℕ) :
    Cut (exitW z n) (pt z) (Ray.geometry hWin z (halfRay k θ b z h) n) := by
  obtain ⟨ht, he⟩ := trk_fine hf n
  have hw := hf.walks
  set T := Ray.endTime (around hWin z) (halfRay k θ b z h) n
  have hp : ∀ t ≤ T, Xr k θ b z h t = (halfRay k θ b z h n).η t + z := fun t ht => by
    show N25_6Fin.posAt _ _ _ + z = _
    rw [(hw.read ht).2]
  obtain ⟨h1, h2, -⟩ := (hw.cons n).1
  have hfin : (Ray.geometry hWin z (halfRay k θ b z h) n).finish = pt (Xr k θ b z h T) := by rw [he]; exact crv_finish ht
  refine ⟨?_, fun x hx hxW => ?_, ?_⟩
  · rw [hfin, hp T le_rfl]
    rintro ⟨w, hwV, e⟩
    exact h1 (add_right_cancel (OnePoint.coe_injective e) ▸ hwV)
  · rw [hfin]
    rw [he] at hx
    rw [show ht.crv = Curve.ofRaw ht.raw from rfl, N15_3G1Cut.trace_ofRaw] at hx
    obtain ⟨u, rfl⟩ := hx
    rw [← N43_1Fin.ex_coe ht.raw u] at hxW ⊢
    rcases u.2.1.eq_or_lt with h0 | h0
    · left; rw [← h0]; exact ht.at_zero
    · right
      obtain ⟨t, htT, htu⟩ := Trk.exists_ti (T := T) u.2 h0
      rw [← htu, ht.at_ti htT] at hxW ⊢
      rcases htT.lt_or_eq with h3 | h3
      · refine absurd ⟨_, h2 t h3, ?_⟩ hxW
        exact congrArg pt (hp t htT)
      · rw [h3]; rfl
  · rw [hfin]
    exact fun e => (N43_3Fin.ray_inj hf hs).2 T ⟨n, le_rfl⟩ (OnePoint.coe_injective e)

/-- **The curve of a ray gives its codes.** -/
theorem ae_codes (hk : flowing k) (hk' : k ≤ 8 / 3) (hb : b.valid) (hz : z ∈ H) :
    ∀ᵐ h ∂b.law, (halfPath k θ b z h).Simple ∧ (halfPath k θ b z h).start = pt z ∧
      ∀ n, (Ray.geometry hWin z (halfRay k θ b z h) n).Prefix (halfPath k θ b z h) ∧
        Cut (exitW z n) (pt z) (Ray.geometry hWin z (halfRay k θ b z h) n) := by
  filter_upwards [N43_4Fin.ae_rep (θ := θ) hk hk' hb hz, ae_level_simple (θ := θ) hk hk' hb hz,
    ae_fine_half (θ := θ) hk hb hz] with h ⟨⟨g, q, hg, _⟩, h1⟩ h2 h3
  refine ⟨hg.simple, ?_, fun n => ⟨h1 n, code_cut h3 h2 n⟩⟩
  rw [hg.eq, N4_3Rep.start_ofRaw, hg.zero]

end RayAux

open RayAux in
/-- **The rays from a dense family of seeds give the field.** -/
theorem rayStep : RayStep := by
  intro k θ b z hk0 hk2 hb hz
  have hk : flowing k := ⟨hk0, by linarith⟩
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 ⟨i, rfl⟩
  have hP := isProb_law hk hb
  have hHt := half_greenian.2.1
  have hlaw : (Background.proper hWin b.mean).law = b.law := ite_eq_right hHt
  have hSF : SameField (.proper hWin b.mean) k b.law z (fun _ => θ) id fun h n => halfRay k θ b (z n) h :=
    ⟨hk, half_fits hb, hP, ⟨aemeasurable_id, by rw [hlaw]; exact Measure.map_id⟩, fun n => (version hk hb (hzH n)).2⟩
  obtain ⟨h1, h2⟩ := frozen26_3 (.proper hWin b.mean) k b.law z θ id _ hz.1 hSF
  obtain ⟨h3, h4⟩ := h2 hHt
  obtain ⟨-, f, -, hf⟩ := h1 (Or.inr (h4 (h3 scDomain_hWin)))
  refine ⟨{h | f (geometries hWin z fun n => halfRay k θ b (z n) h) = h ∧
    ∀ i, (halfPath k θ b (z i) h).Simple ∧ (halfPath k θ b (z i) h).start = pt (z i) ∧
      ∀ n, (Ray.geometry hWin (z i) (halfRay k θ b (z i) h) n).Prefix (halfPath k θ b (z i) h) ∧
        Cut (exitW (z i) n) (pt (z i)) (Ray.geometry hWin (z i) (halfRay k θ b (z i) h) n)}, ?_, ?_⟩
  · filter_upwards [hf, ae_all_iff.2 fun i => ae_codes (θ := θ) hk (by linarith) hb (hzH i)] with h a1 a2
    exact ⟨a1, a2⟩
  · rintro h ⟨a1, a2⟩ h' ⟨b1, b2⟩ he
    rw [← a1, ← b1]
    congr 1
    funext i n
    obtain ⟨c1, c2, c3⟩ := a2 i
    obtain ⟨-, -, d3⟩ := b2 i
    refine cut_unique c1 (c3 n).1 (he i ▸ (d3 n).1) (c2 ▸ (c3 n).2) (c2 ▸ (d3 n).2)

end IGBlueprint.Lib.N44_1Fin
