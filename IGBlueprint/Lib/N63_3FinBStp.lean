import IGBlueprint.Lib.N63_3FinBCpy

/-!
# Node 63.3: `LaunchStep` and `FreshStep`

`Two`: what is used in one clean host for one side; `two_host`. The four cases: the arc and the first copy start at the end of the stem (`out_beg`), the arc
starts along a contact of the last copy (`out_land`), the first copy starts along a fresh contact of the arc (`out_land`), and the arc and the last copy have a
common genuine contact (`out_con`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Slit LogLift)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N63_1Fin (lau Fs Fo pos)
open IGBlueprint.Lib.N50_2Fin (field)

/-- What the two steps use in one clean host. -/
structure Two (S₀ : Set Sample) (u : ℂ) (d : Host) (s : Side) : Prop where
  ctx : Ctx d
  bca : Bca (dual d.K) S₀
  cpy : Cpy S₀ s (arr d u s)
  skp : Skp (arr d u s)
  lft : ∃ T, LogLift (arr d u s).z (arr d u s).stem T
  sid : active d s → Sid (dual d.K) s.opp.θ S₀ d.b.h d.outC (lau d.K (depth d) s) (arC d s) (Fs d.K (depth d) s (field d)) (arM d s)
  beg : active d s → ∃ p₀, qr d s 1 = realPt p₀ ∧ Beg (arM d s) (lau d.K (depth d) s) s (dual d.K - 4) (qr d s) 1 p₀

theorem two_host (R25 : N43_2Fin.R25.Repaired25_6) (I : Inp) {u : ℂ} (hu : u ∈ H) : ∃ S : ℝ → Set Sample, Every fun d => ∀ s, Two (S d.K) u d s := by
  obtain ⟨S, hS⟩ := exists_bca
  refine ⟨S, fun K z L R hK hR => ?_⟩
  filter_upwards [ctx_host I K z L R hK hR, edg_host I K z L R hK hR, N63_1Fin.rys_host K z L R hK hR, N63_1Fin.fld_host I K z L R hK hR, arc_host I hS K z L R hK hR,
    cpy_host R25 I hu hS K z L R hK hR, skp_host I hu K z L R hK hR] with x h1 h2 h3 h4 h5 h6 h7 i j hc s
  have C := h1 i j hc
  have P := h6 i j hc s
  obtain ⟨Q, T⟩ := h7 i j hc s P.hit
  exact ⟨C, hS K hK, P, Q, T, fun hs => arc_sid C (h5 i j hc s hs) (h4 i j hc s), fun hs => arc_beg C (h2 i j hc) (h3 i j hc) hs⟩

theorem inc_half {f g : ℝ → Sph} {T t : ℝ} {F : Set Sph} (H : Inc f g T t) (h : ∃ r < t, ∀ q ∈ Ioo r t, g q ∈ F) : ∃ r < T, ∀ q ∈ Ioo r T, f q ∈ F := by
  obtain ⟨T₀, h0, t₀, φ, H⟩ := H
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', e⟩ := H.onto h0.le (y := max r t₀) ⟨le_max_right _ _, max_le hr.le (H.lt h0).le⟩
  have h1 : r' < T := lt_of_le_of_ne hr'.2 fun h2 => by
    rw [h2, H.hi] at e
    exact absurd e (max_lt hr (H.lt h0)).ne'
  refine ⟨r', h1, fun q hq => ?_⟩
  have hq' : q ∈ Icc T₀ T := ⟨hr'.1.trans hq.1.le, hq.2.le⟩
  rw [H.eq q hq']
  refine h _ ⟨?_, by rw [← H.hi]; exact H.mono hq' ⟨h0.le, le_rfl⟩ hq.2⟩
  exact (le_max_left _ _).trans_lt (e ▸ H.mono hr' hq' hq.1)

variable {S₀ : Set Sample} {u : ℂ} {d : Host} {s : Side}

theorem Two.csid (W : Two S₀ u d s) : Sid (dual d.K) s.opp.θ S₀ d.b.h d.outC (nwrd (arr d u s) (arr d u s).turns) (nrun (arr d u s) (arr d u s).turns)
    (nlyr (arr d u s) (arr d u s).turns) (nmap (arr d u s) (arr d u s).turns) := cpy_sid W.ctx W.cpy le_rfl

/-- The genuine contacts of the completion, in the last copy. -/
theorem Two.copy (W : Two S₀ u d s) {t : ℝ} (h : Agn (arr d u s) t) :
    (t = 1 ∧ 0 < (arr d u s).chosen.sign * (arr d u s).x ∧
      Out (fun u' => nmap (arr d u s) (arr d u s).turns ((nrun (arr d u s) (arr d u s).turns).run u')) (zr (arr d u s)) 0 1) ∨
    ∃ r x₀, Ctc (nmap (arr d u s) (arr d u s).turns) (nwrd (arr d u s) (arr d u s).turns) (nrun (arr d u s) (arr d u s).turns) s (dual d.K - 4) r x₀ ∧
      Inc (fun u' => nmap (arr d u s) (arr d u s).turns ((nrun (arr d u s) (arr d u s).turns).run u')) (zr (arr d u s)) r t ∧
      Out (fun u' => nmap (arr d u s) (arr d u s).turns ((nrun (arr d u s) (arr d u s).turns).run u')) (zr (arr d u s)) r t := by
  obtain ⟨X, hX⟩ := W.csid.gd.2
  rcases h with ⟨rfl, h⟩ | ⟨r, hr, rfl, x, p, h1, h2, h3⟩
  · left
    obtain ⟨-, ht⟩ := W.cpy.idx h
    have B := cpy_beg W.ctx W.cpy W.lft h
    have H := cpy_agr (r₁ := 0) (r₂ := 1/2) hX.run0 (fun _ => by rw [B.bk.val]; unfold zr; rw [ite_eq_left le_rfl]) le_rfl (fun _ => ht) (by norm_num)
    rw [show ((arr d u s).turns + 1 + 0 : ℝ) = 1 by rw [ht]; norm_num] at H
    exact ⟨rfl, h, _, by norm_num, _, _, H⟩
  · right
    have H := fun {r₁ r₂ : ℝ} (h1 : 0 < r₁) (h2 : r₂ < 1) => cpy_agr (a := arr d u s) (r₁ := r₁) (r₂ := r₂) hX.run0 (fun ht => by
      rw [← N7_3Fin.realPt_zero, nmap_vv (oki_end _ _), vv_end, add_zero]
      exact ((W.cpy.facts.slit.corner _).2 (by cases (arr d u s).chosen <;> simp)).trans W.cpy.facts.slit.finish.symm) h1.le (fun h => absurd h h1.ne') h2
    exact ⟨r, x, cpy_ctc W.ctx W.cpy W.skp hr h1 h2 h3, ⟨r/2, by linarith [hr.1], _, _, H (by linarith [hr.1]) hr.2⟩,
      ⟨(1+r)/2, by linarith [hr.2], _, _, H hr.1 (by linarith [hr.2])⟩⟩

theorem Two.flow (W : Two S₀ u d s) : flowing (dual d.K) ∧ -2 < dual d.K - 4 := by
  have hk := N63_1Fin.dual_flow W.ctx.hK
  refine ⟨hk, ?_⟩
  have h1 := W.ctx.hK.1
  have h2 := W.ctx.hK.2
  have h3 : (2 : ℝ) < dual d.K := by unfold dual; rw [lt_div_iff₀ (by linarith)]; linarith
  linarith

/-- **The launch at the switch.** -/
theorem Two.launch (W : Two S₀ u d s) (hs : active d s) {t : ℝ} (hA : Agn (arr d u s) t) (hh : ∃ r < t, ∀ q ∈ Ioo r t, zr (arr d u s) q ∈ half)
    (HI : Inc (qr d s) (zr (arr d u s)) 1 t) : Out (qr d s) (zr (arr d u s)) 1 t := by
  have A := W.sid hs
  have A' := W.csid
  obtain ⟨hk, -⟩ := W.flow
  obtain ⟨p₀, hp, Bg⟩ := W.beg hs
  obtain ⟨φ, H, -⟩ := arc_agr W.ctx A.gd hs
  have O1 : Out (qr d s) (fun u => arM d s ((arC d s).run u)) 1 0 := Out.symm ⟨1, one_pos, _, _, H⟩
  obtain ⟨X, hX⟩ := A.gd.2
  rcases W.copy hA with ⟨rfl, h1, h2⟩ | ⟨r, x₀, K, h1, h2⟩
  · have S := W.cpy.facts.slit
    have Cg := cpy_beg W.ctx W.cpy W.lft h1
    have hz : ∀ r ≤ (1 : ℝ), zr (arr d u s) r = (arr d u s).stem.run r := fun r hr => ite_eq_left hr
    have hpx : p₀ = (arr d u s).x := by
      have h3 := HI.eq
      rw [hp, hz 1 le_rfl, S.run_one] at h3
      exact Complex.ofReal_injective (OnePoint.coe_injective h3)
    have F := Bg.fw
    rw [hpx] at F
    refine O1.trans (Out.trans (out_beg hk W.bca.rig W.bca.rds A.inc A'.inc A.gd.1 A'.gd.1 Bg.near Bg.back Cg.near Cg.back (P := zr (arr d u s)) (t₀ := 1) ?_ ?_
      (Bg.bk.trans HI) Cg.bk F (cpy_whole S (W.cpy.idx h1).1) A.rdg A'.rdg) h2)
    · exact (N60_4Fin.run_cont _).continuousOn.congr fun r hr => hz r hr.2
    · intro r hr h3
      rw [hz r hr.2.le, hz 1 le_rfl, S.run_one] at h3
      exact Slit.real_notMem_half _ (h3 ▸ S.run_half hr)
  · obtain ⟨X', hX'⟩ := A'.gd.2
    exact O1.trans (Out.trans (out_land hk W.bca.rig W.bca.rds A.inc A'.inc A.gd.1 Bg.near Bg.back hX.inj hX.run0 hX' K.time K.run K.ray K.mark K.cum K.real
      (half_near A'.gd K (inc_half h1 hh)) (Bg.bk.trans (HI.trans h1.symm)) Bg.fw A.rdg A'.rdg) h2)

/-- **The common step on a fresh shore.** -/
theorem Two.fresh (W : Two S₀ u d s) {T t : ℝ} (hF : Fre d s T) (hA : Agn (arr d u s) t) (HI : Inc (qr d s) (zr (arr d u s)) T t) :
    Out (qr d s) (zr (arr d u s)) T t := by
  obtain ⟨hs, r, hr, rfl, e, hf⟩ := hF
  have A := W.sid hs
  have A' := W.csid
  obtain ⟨hk, hv⟩ := W.flow
  obtain ⟨φ, H, hφ⟩ := arc_agr W.ctx A.gd hs
  obtain ⟨v, hv', e1⟩ := H.onto zero_le_one (y := 1 + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hv0 : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv'.1 fun h => by rw [← h, H.lo] at e1; linarith [hr.1],
    lt_of_le_of_ne hv'.2 fun h => by rw [h, H.hi] at e1; linarith [hr.2]⟩
  have I1 : Inc (fun u => arM d s ((arC d s).run u)) (qr d s) v (1 + r) := ⟨0, hv0.1, _, _, e1 ▸ H.part le_rfl hv'.2⟩
  have O1 : Out (fun u => arM d s ((arC d s).run u)) (qr d s) v (1 + r) := ⟨1, hv0.2, _, _, e1 ▸ H.part hv'.1 le_rfl⟩
  obtain ⟨x₁, K₁⟩ := arc_ctc W.ctx A.gd hs hv0 (e := e) (by rw [hφ v hv', e1, add_sub_cancel_left]; exact hf)
  obtain ⟨X, hX⟩ := A.gd.2
  obtain ⟨X', hX'⟩ := A'.gd.2
  rcases W.copy hA with ⟨rfl, h1, h2⟩ | ⟨r', x₀, K, h1, h2⟩
  · have S := W.cpy.facts.slit
    have Cg := cpy_beg W.ctx W.cpy W.lft h1
    have hl := half_near A.gd K₁ (inc_half (I1.trans HI) ⟨0, one_pos, fun q hq => by
      show zr (arr d u s) q ∈ half
      unfold zr; rw [ite_eq_left hq.2.le]; exact S.run_half ⟨hq.1.le, hq.2⟩⟩)
    exact O1.symm.trans (Out.trans (Out.symm (out_land hk W.bca.rig W.bca.rds A'.inc A.inc A'.gd.1 Cg.near Cg.back hX'.inj hX'.run0 hX K₁.time K₁.run K₁.ray K₁.mark
      K₁.cum K₁.real hl (Cg.bk.trans (I1.trans HI).symm) Cg.fw A'.rdg A.rdg)) h2)
  · exact O1.symm.trans (Out.trans (out_con W.bca.uni hk hv subset_rfl A.inc A'.inc hX hX' K₁.time K.time K₁.run K.run K₁.ray K.ray K₁.mark K.mark K₁.cum K.cum
      K₁.real K.real A.rdg A'.rdg (I1.trans (HI.trans h1.symm))) h2)

/-- **`LaunchStep`.** -/
theorem launchStep (R25 : N43_2Fin.R25.Repaired25_6) : LaunchStep := by
  intro I _ u hu K z L R hK hR
  obtain ⟨S, hS⟩ := two_host R25 I hu
  filter_upwards [hS K z L R hK hR] with x h i j hc s
  exact fun hs t _ hA hh HI => (h i j hc s).launch hs hA hh HI

/-- **`FreshStep`.** -/
theorem freshStep (R25 : N43_2Fin.R25.Repaired25_6) : FreshStep := by
  intro I _ u hu K z L R hK hR
  obtain ⟨S, hS⟩ := two_host R25 I hu
  filter_upwards [hS K z L R hK hR] with x h i j hc s
  exact fun T t hF _ hA HI => (h i j hc s).fresh hF hA HI

end IGBlueprint.Lib.N63_3Fin
