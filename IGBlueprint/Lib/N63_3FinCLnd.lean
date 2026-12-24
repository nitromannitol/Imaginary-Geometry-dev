import IGBlueprint.Lib.N63_3FinCWei

/-!
# Node 63.3: `LandStep`

**`landStep`**: a listed ray which comes with the stem to a genuine landing, on the other side of the origin than the first copy, goes on with the first copy. The repaired
25.6 is a hypothesis, as in the other steps.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (Sample Rigid Reads Carrier testOf cap_pts)
open IGBlueprint.Lib.N28_2Fin (Twin)
open IGBlueprint.Lib.N63_1Fin (Pw Pw_facts)

/-- Twins go on together. -/
theorem twin_out {a b : Passage} {s u : ℝ} (h : Twin a b s u) : Out (Ps a) (Ps b) s u := by
  obtain ⟨w, hw, σ, h0, hf⟩ := h.co
  exact ⟨w, hw, σ w, σ, hf.cont, hf.mono, h0, rfl, fun r hr => congrArg pt (hf.pos r hr).symm⟩

/-- The completion after the landing is the first copy. -/
theorem zr_fst {a : Arrival} (S : IGBlueprint.Lib.N62_7Fin.Slit a.stem a.z a.x a.port a.seam) (h0 : (nrun a 0).run 0 = pt 0) {F : SphereMap} :
    Out (F ∘ zr a) (fun u => F (nmap a 0 ((nrun a 0).run u))) 1 0 := by
  refine ⟨2, one_lt_two, 1, fun r => r - 1, by fun_prop, fun x _ y _ hxy => sub_lt_sub_right hxy 1, by norm_num, by norm_num, fun r hr => congrArg F ?_⟩
  rcases hr.1.eq_or_lt with h1 | h1
  · rw [← h1]
    have h2 : vv a 0 0 = a.port a.chosen := by unfold vv; simp
    unfold zr
    rw [ite_eq_left le_rfl, sub_self, h0, S.run_one, ← N7_3Fin.realPt_zero, nmap_vv (fun _ => by rw [mul_zero]; exact (IGBlueprint.Lib.N62_7Fin.width_pos S).ne), h2]
    exact ((S.corner _).2 (by cases a.chosen <;> simp)).symm
  · have h2 : num r = 0 := by
      have h3 : ⌈r⌉₊ ≤ 2 := Nat.ceil_le.2 (by exact_mod_cast hr.2)
      unfold num; omega
    unfold zr
    rw [ite_eq_right (not_le.2 h1), h2, Nat.cast_zero, sub_zero]

namespace Hos

variable {S : Set Sample} {d : Host} {u : ℂ} {s : Side} (h : Hos S d u s)
include h

/-- **A genuine landing.** -/
theorem gen_land (P : Cpy S s (arr d u s)) {σ : Side} (hc : σ.opp = (arr d u s).chosen) (hx : 0 < σ.sign * (arr d u s).x) {l : ℕ} {v : ℝ}
    (hA : Inc (d.outC ∘ zr (arr d u s)) (Ps (Pw d l s)) 1 v) : Out (d.outC ∘ zr (arr d u s)) (Ps (Pw d l s)) 1 v := by
  have S0 := h.slit
  obtain ⟨T₀, hN, A, C, s', t', O, haO, tA, tC, hfr, hrl, hlb, hD⟩ := h.land_con hx hA
  have hpos := h.gap_pos hc hx
  obtain ⟨w1, w2⟩ := h.wgt_fst hc hx
  obtain ⟨B, hB, f1, f2, -⟩ := h.out_fld
  obtain ⟨E, hE, -⟩ := h.rys
  obtain ⟨nE, n, hn⟩ := hE d.i σ
  obtain ⟨p1, p2, -⟩ := Pw_facts nE hn
  obtain ⟨nE', n', hn'⟩ := hE l s
  obtain ⟨p1', p2', -⟩ := Pw_facts nE' hn'
  have hcont := N63_1Fin.outC_cont h.ctx.X
  have hinj := outC_inj h.ctx.hc
  have hfin : ∀ p ∈ half, ∃ z : ℂ, d.outC p = pt z := fun p hp => by
    obtain ⟨z, -, e⟩ := N63_1Fin.outC_mem h.ctx.X hp; exact ⟨z, e.symm⟩
  -- the receiver
  obtain ⟨D, e1, e2, hR⟩ := rcn_of (F := d.outC) hcont (hinj.mono subset_closure) (fun p hp => by
      obtain ⟨z, e⟩ := hfin p hp; exact ⟨z, mem_univ _, e.symm⟩) f1 hB p2 (fun t => by rw [p1]; exact (nE.ridge _).arc t) hN tA
  have e3 : D.s.opp = σ := by rw [e1]; cases σ <;> rfl
  -- the stem
  have hrun : ∀ r ∈ Icc (0 : ℝ) 1, (arr d u s).stem.run r = pt (value ((arr d u s).stem.run r)) := fun r hr => by
    obtain ⟨w, -, e⟩ := S0.run_pt hr; rw [e]; rfl
  obtain ⟨T₁, hT₁, v₀, ω, hω⟩ := hA
  obtain ⟨-, δ, hδ, τ, t0, -, t2, t3, t4, t5, -⟩ := tC.fwd
  obtain ⟨s₀, hs₀, hs₁⟩ : ∃ s₀ ∈ Ico (0 : ℝ) 1, ∀ r ∈ Icc s₀ 1, r ∈ Icc T₁ 1 ∧ ω r ∈ Icc (v - δ) (v + δ) := by
    have h1 : ContinuousWithinAt ω (Iic 1) 1 := by
      have := hω.cont 1 ⟨hT₁.le, le_rfl⟩
      rwa [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsLE hT₁] at this
    have h2 : ∀ᶠ r in 𝓝[≤] (1 : ℝ), ω r ∈ Icc (v - δ) (v + δ) := h1 (by rw [hω.hi]; exact Icc_mem_nhds (by linarith) (by linarith))
    obtain ⟨p, hp, hp'⟩ := (mem_nhdsLE_iff_exists_Icc_subset (a := (1 : ℝ))).1 h2
    exact ⟨max (max T₁ p) 0, ⟨le_max_right _ _, max_lt (max_lt hT₁ hp) one_pos⟩, fun r hr =>
      ⟨⟨((le_max_left _ _).trans (le_max_left _ _)).trans hr.1, hr.2⟩, hp' ⟨((le_max_right _ _).trans (le_max_left _ _)).trans hr.1, hr.2⟩⟩⟩
  have hs01 : Icc s₀ 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs₀.1
  -- the cap
  obtain ⟨V, hVO, R, T, hi, ht, Cd⟩ := exists_cpd (k := dual d.K) (S := S) (Z := fun r => value ((arr d u s).stem.run r)) (h := d.b.h) (σ := τ ∘ ω) (O := O) (C := C)
    (q := σ.sign * (arriveHeight (dual d.K) (arr d u s).index σ.opp - (arr d u s).c) / lam (dual d.K) - 2) hR (by rw [e2]; exact hinj) hfr (by rw [tA.pos]; exact haO) tC.pb
    ⟨_, by rw [e3]; exact hD⟩ (by rw [e3, e1]; exact fun V hV hcl N hN => hlb σ _ hD hpos V hV hcl N hN)
    (vl_cont (N60_4Fin.run_cont _).continuousOn hrun) (fun r hr => by
      obtain ⟨w, hw, e⟩ := S0.run_half hr
      show value ((arr d u s).stem.run r) ∈ H
      rw [← e]; exact hw) (by show value ((arr d u s).stem.run 1) = _; rw [S0.run_one]; rfl) hs₀ (by rw [Function.comp, hω.hi, t0])
    (t3.comp (hω.cont.mono fun r hr => (hs₁ r hr).1) fun r hr => (hs₁ r hr).2)
    (fun x hx y hy hxy => t4 (hs₁ x hx).2 (hs₁ y hy).2 (hω.mono (hs₁ x hx).1 (hs₁ y hy).1 hxy)) fun r hr => ⟨t2 (hs₁ r hr).2, by
      have h1 := hω.eq r (hs₁ r hr).1
      have h2 : zr (arr d u s) r = (arr d u s).stem.run r := ite_eq_left hr.2
      simp only [Function.comp_apply, h2] at h1
      show D.F (pt (value ((arr d u s).stem.run r))) = pt (C.pos (τ (ω r)))
      rw [e2, ← hrun r (hs01 hr), h1, t5 _ (hs₁ r hr).2]; rfl⟩
  rw [e3, e1, e2] at *
  rw [hc] at Cd ht w1
  obtain ⟨c₁, g₁, hcg, heq⟩ := ht
  obtain ⟨q1, q2⟩ := Prod.mk.inj heq
  obtain ⟨G, e₀, he₀, hG, hM⟩ := cap_cpy S0 Cd
  have W := cpy_sid h.ctx P (Nat.zero_le _)
  obtain ⟨X, hX⟩ := W.gd.2
  obtain ⟨i1, i2, i3, -, -, -, ⟨x, y, ⟨-, g1, g2, -⟩, -⟩, -⟩ := id hi
  have hlt : Lift (halfDisk 2) R.chart.f R.arg := by have := i2.1; rwa [i1] at this
  have hdf : DifferentiableOn ℂ R.chart.f (halfDisk 2) := by
    refine (f1.comp Cd.diff Cd.up).congr fun z hz => ?_
    show _ = value (d.outC (pt (T z)))
    rw [(Cd.coord z (subset_closure hz)).2]; rfl
  have hif : InjOn R.chart.f (halfDisk 2) := by rw [i1] at g2; exact g2.mono subset_closure
  have hoff : -C.offset = s.opp.θ * chi (dual d.K) := by rw [show C.offset = (Pw d l s).offset by first | exact tC.fwd.1 | exact tC.fwd.1.symm, Pw_off, neg_neg]
  have hfV : MapsTo R.chart.f (points (hCap 2)) (points V) := fun z hz => by rw [cap_pts] at hz; exact i3 ⟨z, hz, rfl⟩
  have hac : ContinuousOn R.arg (points (hCap 2)) := by rw [cap_pts]; exact hlt.1
  have hfld : restrictField (hCap 2) g₁ = coordField (hCap 2) R.chart.f R.arg (chi (dual d.K)) (shift d.b.h (s.opp.θ * chi (dual d.K))) := by
    rw [← q2, ← hoff]
    show coordField (hCap 2) R.chart.f R.arg (chi (dual d.K)) (shift (restrictField V (restrictField O d.b.h)) (-C.offset)) = _
    rw [N21_2.restrictField_trans hVO (fun z _ => mem_univ z), ← N21_2.restrict_shift (fun z _ => mem_univ z)]
    exact N62_8Fin.pull_restrict (fun z _ => mem_univ z) _ (by rw [cap_pts]; exact hdf) (by rw [cap_pts]; exact hif) hfV hac _
  have hww : (arr d u s).chosen.opp = σ := by rw [← hc]; cases σ <;> rfl
  obtain ⟨t₁, ht₁, ς, k0, k1, k2, k3, k4, k5⟩ := cap_go h.flow h.rig h.rea hcg W.gd.1 (N62_8Fin.cum_one _ _ le_rfl) N27_4Fin.one_cum_opp w1 (by rw [hww]; exact w2)
    hdf hif (fun _ _ => mem_univ _) hlt hfld W.rdg hG (he₀.trans one_le_two) fun z hz => by
      show _ = value (d.outC (nmap (arr d u s) 0 (pt (G z))))
      rw [hM z hz.2 (le_of_lt hz.1), (Cd.coord z (subset_closure (half_mono (he₀.trans one_le_two) hz))).2]; rfl
  have h9 := cap_out tC.pb hi Cd q1 hG hM hX.inj hX.run0 ht₁ k0 k1 k2 k3 k4 k5
  exact ((zr_fst S0 hX.run0).trans h9.symm).trans (twin_out tC.symm)

end Hos

/-- **The step `LandStep`.** -/
theorem landStep (R25 : N43_2Fin.R25.Repaired25_6) : LandStep := by
  intro I u hu
  obtain ⟨S, hS⟩ := exists_bca
  have h1 := every_and (ctx_host I) (every_and (lan_host R25 I hu (fun K hK => (hS K hK).car)) (skp_host I hu))
  have h2 := every_and (stem_host R25 I hu) (cop_host R25 I hu)
  have h3 := every_and N63_1Fin.rys_host (N63_1Fin.pair_host (S := S) (fun K hK => (hS K hK).car))
  refine every_mono (every_and (every_and h1 (every_and h2 h3)) (cpy_host R25 I hu hS)) fun d hK H s => ?_
  obtain ⟨⟨⟨a1, a2, a3⟩, ⟨a4, a5⟩, a6, a7⟩, a8⟩ := H
  have h : Hos (S d.K) d u s := ⟨a1, a2 s, (a3 s (a2 s).hit).1, (a3 s (a2 s).hit).2, a4 s, a5 s, a6, a7, (hS _ hK).rig, (hS _ hK).rds⟩
  intro a hn l v hv
  have hx : 0 < a.chosen.opp.sign * a.x := by
    rw [N63_1Fin.sign_opp]
    have h4 : ¬ 0 < a.chosen.sign * a.x := fun h => hn (Or.inl ⟨rfl, h⟩)
    have h5 : a.chosen.sign * a.x ≠ 0 := mul_ne_zero (by cases a.chosen <;> simp [Side.sign]) h.skp.xz
    have h6 := lt_of_le_of_ne (not_lt.1 h4) h5
    linarith
  exact h.gen_land (a8 s) (by cases a.chosen <;> rfl) hx hv.2

end IGBlueprint.Lib.N63_3Fin
