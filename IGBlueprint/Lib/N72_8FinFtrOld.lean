import IGBlueprint.Lib.N72_7FinFnrBnk
import IGBlueprint.Lib.N72_6FinCrtDet
import IGBlueprint.Lib.N66_1FinRSid

/-!
# Node 72.8, B2: the clock of the old right side on the lap

`old_clock`: the old right side runs along the lap from the image of `0` to the image of `-1`. So for an increasing function `m` into the lap its times are decreasing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Ftr

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Good real_cl)
open IGBlueprint.Lib.N72_5Fin (WalkTests)
open IGBlueprint.Lib.N72_7Fin (Cur lap_old lap_start)

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : IGBlueprint.ConeCollision}

/-- **The clock of the old right side on the lap.** -/
theorem old_clock (hg : Good p x.1) (hd : Cur p S x d) {m : ℝ → ℝ} {I : Set ℝ} (hc : ContinuousOn m I) (hm : StrictMonoOn m I) (hi : MapsTo m I (Ioo (-1) 0)) :
    ∃ ν : ℝ → ℝ, ContinuousOn ν I ∧ StrictAntiOn ν I ∧ MapsTo ν I (Ioo 0 1) ∧ ∀ v ∈ I, (d.old .right).run (ν v) = d.embed (realPt (m v)) := by
  have h5 : d.remainder.start = d.lap.finish := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h.2
  have hlap : d.lap = (linePiece 0 (-1)).map d.embed := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  set B := d.old .right with hB
  have Bs : B.Simple := hd.lap.2.1
  obtain ⟨θ, hθ, e1, -⟩ := N60_4Fin.join_split (X := d.lap) (Y := d.remainder) h5.symm
  rw [← hd.lap.1, ← hB] at e1
  set F : ℝ → Sph := fun u => d.embed (realPt (0 + u * (-1 - 0))) with hF
  have cF : ContinuousOn F (Icc 0 1) :=
    hE.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn fun u _ => real_cl _
  have iF : InjOn F (Icc 0 1) := fun u _ v _ h => by
    have := N7_3Fin.realPt_inj (N72_6Fin.emb_inj hg hd.rcd (real_cl _) (real_cl _) h)
    linarith
  have e2 : B.part 0 θ = Curve.ofFun F := by
    rw [e1, hlap]
    exact N62_7Fin.map_ofFun (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn cF
  have mem : ∀ u ∈ Icc (0 : ℝ) 1, F u ∈ B.run '' Icc 0 1 := fun u hu => by
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked cF
    have h1 : F u ∈ (B.part 0 θ).trace := by rw [e2, ← hφ.run u hu]; exact ⟨φ u, hφ.maps hu, rfl⟩
    rw [N15_1.trace_part B le_rfl hθ.1 hθ.2] at h1
    exact image_mono (Icc_subset_Icc le_rfl hθ.2) h1
  set J := Function.invFunOn B.run (Icc 0 1) with hJ
  have cJ : ContinuousOn J (B.run '' Icc 0 1) := N66_1Fin.cont_inv isCompact_Icc (N17_2Window.continuous_run B).continuousOn Bs
  have J1 : ∀ y ∈ B.run '' Icc 0 1, J y ∈ Icc (0 : ℝ) 1 ∧ B.run (J y) = y := fun y hy => ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
  have eF : ∀ y : ℝ, F (-y) = d.embed (realPt y) := fun y => by show d.embed (realPt _) = _; congr 2; ring
  have mI : ∀ v ∈ I, -m v ∈ Icc (0 : ℝ) 1 := fun v hv => ⟨by linarith [(hi hv).2], by linarith [(hi hv).1]⟩
  have ord : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u < v → J (F u) < J (F v) := fun {u v} hu hv huv =>
    (N72_7Fin.Fnr.lap_order Bs le_rfl hθ.1 hθ.2 cF iF e2 hu hv huv (J1 _ (mem u hu)).1 (J1 _ (mem v hv)).1 (J1 _ (mem u hu)).2 (J1 _ (mem v hv)).2).2.1
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun v => J (F (-m v)), ?_, fun v hv v' hv' h => ord (mI v' hv') (mI v hv) (neg_lt_neg (hm hv hv' h)), fun v hv => ?_, fun v hv => ?_⟩
  · exact cJ.comp (cF.comp hc.neg mI) fun v hv => mem _ (mI v hv)
  · exact ⟨(J1 _ (mem 0 i0)).1.1.trans_lt (ord i0 (mI v hv) (by linarith [(hi hv).2])), (ord (mI v hv) i1 (by linarith [(hi hv).1])).trans_le (J1 _ (mem 1 i1)).1.2⟩
  · show B.run (J (F (-m v))) = _
    rw [(J1 _ (mem _ (mI v hv))).2, eF]

/-- **The old right side is on the lap until the foot.** -/
theorem old_lap (hd : Cur p S x d) {u y₀ : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hy : y₀ ∈ Icc (-1 : ℝ) 0) (e : (d.old .right).run u = d.embed (realPt y₀)) :
    ∀ r ∈ Icc 0 u, ∃ y : ℝ, (d.old .right).run r = d.embed (realPt y) := by
  have h5 : d.remainder.start = d.lap.finish := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h.2
  have hlap : d.lap = (linePiece 0 (-1)).map d.embed := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  have tr : d.lap.trace = d.embed '' (realPt '' Icc (-1) 0) := by
    rw [hlap, N72_7Fin.map_tr (hE.mono (by rw [N72_3Fin.Pair.lapF.1]; rintro _ ⟨y, -, rfl⟩; exact real_cl y)), N72_3Fin.Pair.lapF.1]
  obtain ⟨θ, hθ, e1, -⟩ := N60_4Fin.join_split (X := d.lap) (Y := d.remainder) h5.symm
  rw [← hd.lap.1] at e1
  have h1 : (d.old .right).run u ∈ d.lap.trace := by rw [tr, e]; exact ⟨_, ⟨y₀, hy, rfl⟩, rfl⟩
  rw [← e1, N15_1.trace_part _ le_rfl hθ.1 hθ.2] at h1
  obtain ⟨u', hu', e2⟩ := h1
  have h2 : u' = u := hd.lap.2.1 ⟨hu'.1, hu'.2.trans hθ.2⟩ hu e2
  intro r hr
  have h3 : (d.old .right).run r ∈ d.lap.trace := by
    rw [← e1, N15_1.trace_part _ le_rfl hθ.1 hθ.2]; exact ⟨r, ⟨hr.1, hr.2.trans (h2 ▸ hu'.2)⟩, rfl⟩
  rw [tr] at h3
  obtain ⟨_, ⟨y, -, rfl⟩, e3⟩ := h3
  exact ⟨y, e3.symm⟩

end IGBlueprint.Lib.N72_8Fin.Ftr
