import IGBlueprint.Lib.N78_MyvArc
import IGBlueprint.Lib.N78_MziMea

/-!
# Node 78.1, `cx_cond`: a common arc forces the index of gap zero

`signed_at`: `N78_Myv.signed_zeroAt` for a landing with any index `i`: the contact has the height `(i - idx e) * period k`. **`index_back`**: the converse of
`N78_Myv.glueAt`: if the ray and the boundary line run along one arc after the contact, the index is `idx e`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N78_Mzs
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N78_Msm IGBlueprint.Lib.N78_Myv
open IGBlueprint.Lib.N66_1Fin (Seat)
open IGBlueprint.Lib.N28_2Fin (IsPath Twin Fine Fol Co)
open IGBlueprint.Lib.N79_1FedMrg (Turns linePass path_of ride_twin)
open IGBlueprint.Lib.N63_2Fin (Shore wallTurn recordGap)

variable {k : ℝ} {b : Steps} {z : ℂ} {d : ℕ → ℂ} {G : HField}
variable {f : SphereMap} {L : ℂ → ℂ → ℝ} {X : Curve} {S : ℝ → ℝ → ℝ} {y r : ℝ} {ω : ℝ → ℝ} {e : Side} {Y : Passage}

/-- **The height of a contact with the index `i`.** -/
theorem signed_at {v : ℝ} {i : ℤ} (hk : flowing k) {a : Passage} (hao : a.offset = 0) (hYo : Y.offset = 0) (hY : IsPath Y) (hL : PairLift (closure H) (localCoord f) L)
    (hS : Shore a e f L y (e.select 0 π) r ω) (hR : RecAt f L Y y i v) :
    v ∈ Y.I ∧ a.signed Y k (ω 0) v e (((i - idx e : ℤ) : ℝ) * period k) := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = i - idx e := ⟨_, rfl⟩
  let L' : ℂ → ℂ → ℝ := fun z w => L z w + N * fullTurn
  let a' : Passage := ⟨a.I, a.pos, fun s t => a.arg s t + N * fullTurn, a.offset⟩
  have hL' : PairLift (closure H) (localCoord f) L' :=
    ⟨hL.1.add continuousOn_const, fun z hz w hw h => ⟨(N29_1.argOf_add_int_mul _).2 (hL.2 z hz w hw h).1, by
      show L z w + _ = L w z + _; rw [(hL.2 z hz w hw h).2]⟩⟩
  have hS' : Shore a' e f L' y (e.select 0 π) r ω := by
    refine ⟨hS.pos, hS.cont, hS.fin, ?_, hS.time, hS.mono, hS.mem, fun x hx x' hx' h => ?_⟩
    · obtain ⟨d, h1, h2, h3, h4, h5⟩ := hS.arc
      exact ⟨d, h1, h2, h3, h4, h5.1.add continuousOn_const, fun p hp => (N29_1.argOf_add_int_mul _).2 (h5.2 p hp)⟩
    have h1 := hS.arg x hx x' hx' h
    show a.arg _ _ + N * fullTurn = L _ _ + N * fullTurn + _
    rw [h1]; ring
  have hR' : RecAt f L' Y y (idx e) v := by
    obtain ⟨b, r₀, hr, bo, bc, bs, b1, bH, bap, hv, hpt, hev⟩ := hR
    refine ⟨⟨b.I, b.pos, fun s t => b.arg s t + (-N : ℤ) * fullTurn, b.offset⟩, r₀, hr, bo, bc,
      ⟨bs.1.add continuousOn_const, fun p hp => (N29_1.argOf_add_int_mul _).2 (bs.2 p hp)⟩, b1, bH, fun u hu => ?_, hv, hpt, fun u hu => ?_⟩
    · have h1 := bap u hu
      have h2 : b.arg u 1 - Flattening.halfArg .left (b.pos 1 - b.pos u) = i * fullTurn := h1
      show b.arg u 1 + (-N : ℤ) * fullTurn - Flattening.halfArg .left (b.pos 1 - b.pos u) = _
      rw [hN]; push_cast; linarith
    · obtain ⟨p, hp, hpv, hpc, hrel⟩ := hev u hu
      refine ⟨p, hp, hpv, hpc, ?_⟩
      show b.arg u 1 + (-N : ℤ) * fullTurn + (L (b.pos u) (b.pos 1) + N * fullTurn) = _
      rw [← hrel]; push_cast; ring
  obtain ⟨hv, g1, F, g2, g3, m, n, ⟨g4, g4'⟩, g5⟩ := signed_zeroAt hk (a := a') hao hYo hY hL' hS' hR'
  refine ⟨hv, ⟨hS.arc, g1.2.1, g1.2.2⟩, F, g2, g3, m - N, n, ⟨g4.mono fun u hu => ?_, g4'⟩, ?_⟩
  · have hu : a.arg (ω 0) u + N * fullTurn + F.L (a.pos (ω 0)) (a.pos u) = fullTurn * m := hu
    show a.arg (ω 0) u + F.L (a.pos (ω 0)) (a.pos u) = fullTurn * ((m - N : ℤ) : ℝ)
    push_cast; linarith
  · have g5 : 0 = Y.offset - a.offset + ((n - m : ℤ) : ℝ) * period k := g5
    rw [← hN]; push_cast at g5 ⊢; linarith

/-- **A common arc after the contact has the index of gap zero.** -/
theorem index_back {v : ℝ} {i : ℤ} (hk : flowing k) (E : Con k b z d G) (hT : Turns k G X 0 S)
    (hRd : ∀ t ∈ Ioo (0:ℝ) 1, X.run t ∈ half → ∃ j τ, N62_6Fin.Ride (fun s => value (X.run s)) (N43_2Fin.Xr k 0 b (d j) G) (N43_2Fin.Lv k 0 b (d j) G) t τ)
    (hL : PairLift (closure H) (localCoord f) L) (hS : Shore (linePass X S) e f L y (e.select 0 π) r ω) (hω : ω 0 ∈ Ioo (0:ℝ) 1)
    (hX : X.run (ω 0) ∈ half) (hR : RecAt f L (rayPa k b z G) y i v) (hco : Co (rayPa k b z G).pos (fun s => value (X.run s)) v (ω 0)) : i = idx e := by
  have hχ : 0 < chi k := N43_1Fin.chi_pos hk
  have oa : ∀ w', (rayPa k b w' G).offset = 0 := fun w' => by
    show -0 * (Seed.flow k 0 0).σ - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = 0; push_cast; ring
  set a := rayPa k b z G with ha
  have pa : IsPath a := N28_2Fin.Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) (E.fine z (.inl rfl))
  obtain ⟨hv, hsg⟩ := signed_at hk (a := linePass X S) rfl (oa z) pa hL hS hR
  set τ := ω 0
  have hXH : 0 < (value (X.run τ)).im := by
    obtain ⟨u, hu, hu'⟩ := hX
    rw [← hu']; exact hu
  obtain ⟨j, ρ, ε, hε, σ, hσ, hFol, hσL⟩ := hRd τ hω hX
  have hFj := E.fine (d j) (.inr ⟨j, rfl⟩)
  set c := rayPa k b (d j) G with hc
  have pc : IsPath c := N28_2Fin.Fine.isPath (p := .flow k 0 0) (θ := 0) (j := 0) hFj
  set x := linePass X S with hx
  have px : IsPath x := path_of (hT.cont.mono Ioo_subset_Ico_self) (N27_5.liftedSecants_mono Ioo_subset_Ico_self hT.secants)
  set δ := min ε (min (τ / 2) ((1 - τ) / 2)) with hδ
  have δ0 : 0 < δ := lt_min hε (lt_min (by linarith [hω.1]) (by linarith [hω.2]))
  have δ1 : δ ≤ ε := min_le_left _ _
  have δ2 : δ ≤ τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ (1 - τ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have i2 : Icc (τ - δ) (τ + δ) ⊆ Icc (τ - ε) (τ + ε) := Icc_subset_Icc (by linarith) (by linarith)
  have T2 : Twin x c τ (σ τ) := by
    refine ride_twin (u := τ - δ) (t := τ + δ) hχ px pc (oa (d j)).symm ⟨by linarith, by linarith⟩
      (fun s hs => ⟨by linarith [hs.1, hω.1], by linarith [hs.2, hω.2]⟩)
      ⟨hFol.cont.mono i2, hFol.mono.mono i2, fun s hs => ?_⟩ (fun s hs => (hσL s (i2 hs)).1) hXH (hT.banked τ hω hXH)
      (E.seat (d j) (.inr ⟨j, rfl⟩) _ (hσL τ (i2 ⟨by linarith, by linarith⟩)).1)
    have e1 : c.pos (σ s) = _ := hFj.pos_eq (hσL s (i2 hs)).1
    rw [e1]; exact hFol.pos s (i2 hs)
  have T1 : Twin a a v v := by
    obtain ⟨δ', h1, h2, -⟩ := pa.arc v hv
    have h3 : N28_2Fin.Push a a v v := ⟨rfl, δ', h1, id, rfl, h2, h2, continuousOn_id, strictMonoOn_id, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    exact ⟨h3, h3, pa, pa, hv, hv⟩
  have hs1 := N28_2Fin.signed_tr T2 T1 hsg
  obtain ⟨A, C, s', t', T3, T4, hrule⟩ := E.rule j (σ τ) T2.hb v hv hs1.1.2.2 (N63_2Fin.not_sameIn pc pa T2.hb hv hs1)
  have hs2 := N28_2Fin.signed_tr T3 T4 hs1
  -- the common arc, seen by the twins
  have o2 : Co A.pos C.pos s' t' := T3.symm.co.trans ((T2.symm.co.trans hco.symm).trans T4.co)
  have hout := N27_5Fin.matchedOut_of_rule T3.pb T4.pb T3.hb T4.hb hrule o2
  have h0 := ((hrule.2.1 e _ hs2).2.2.2.1).2 hout
  have hsn : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hpr : period k ≠ 0 := by unfold period; positivity
  have h1 := (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hsn)).resolve_right hpr
  exact sub_eq_zero.1 (by exact_mod_cast h1)

end IGBlueprint.Lib.N78_Mzs
