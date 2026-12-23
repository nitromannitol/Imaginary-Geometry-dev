import IGBlueprint.Lib.N61_3FinAgr
import IGBlueprint.Lib.N49_1FinTot

/-!
# Node 61.3: `plainMatch` from the path, the shape and the cap

`near_lift`: near the lifted path the two fields agree. `plain_of`: `plainMatch` at the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N61_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (hd dh)
open IGBlueprint.Lib.N61_2Fin (Pst)
open IGBlueprint.Lib.N59_2Fin (cv cv_pt)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N49_1Fin (Cu)

variable {K : ℝ} {v : ℂ} {O : Set ℂ} {g h : HField} {X A : Curve} {Z : BankPair}

theorem map_trace {f : SphereMap} (hf : ContinuousOn f X.trace) : (X.map f).trace = f '' X.trace := by
  have h1 : ContinuousOn (f ∘ X.run) unitInterval := hf.comp (N17_2Window.continuous_run X).continuousOn fun s hs => ⟨s, hs, rfl⟩
  have h2 : (X.map f).trace = (Curve.ofFun (f ∘ X.run)).trace := rfl
  rw [h2, N5_2.trace_ofFun h1, image_comp]; rfl

/-- The trace of the path of a radial path. -/
theorem path_mem {r : Radial} (hr : Whole r) {S : Set ℂ} (hS : IsClosed S) (h : ∀ s, r.tip s ∈ S) {x : Sph} (hx : x ∈ r.path.trace) :
    ∃ ζ ∈ S, x = pt ζ := by
  rw [N47_2Fin.path_def, N5_2.trace_ofFun hr.cont_path] at hx
  obtain ⟨y, -, rfl⟩ := hx
  unfold N47_2Fin.pathF
  split_ifs
  · exact ⟨_, h _, rfl⟩
  · exact ⟨0, hS.mem_of_tendsto hr.lim (Eventually.of_forall h), rfl⟩

/-- **The readings of two fields which agree near the lifted path.** -/
theorem near_lift (hv : v ∈ H) (hO : IsOpen O) (hag : Ag O g h) (hX : X.liftsFrom v A) (hZ : Z.encloses X) (hXf : X.finish = pt 0)
    (hA : ∀ x ∈ A.trace, ∃ y ∈ O, diskToHalf v x = pt y) :
    agreesNear g h (coverIn v '' (X.trace ∪ Z.rim)) ∧ ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ((Z s).part 0 t).exposedTip →
      ∀ b, ((Z s).part 0 t).coverRead (dual K) v (centeredOut (dual K) g) b ↔ ((Z s).part 0 t).coverRead (dual K) v (centeredOut (dual K) h) b := by
  have hrim : Z.rim ⊆ X.trace := N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered hZ.1)
  have hE : ∀ x ∈ X.trace ∪ Z.rim, ∃ y ∈ O, coverIn v x = pt y := fun x hx => by
    have hx : x ∈ X.trace := hx.elim id fun h => hrim h
    refine hA _ ?_
    rw [← hX.2.2.2.2.2, map_trace hX.2.2.2.2.1]
    exact mem_image_of_mem _ hx
  constructor
  · refine ⟨pt '' O, N2_3.isOpen_pt_image hO, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := hE x hx
      exact ⟨y, hy, e.symm⟩
    · have e : pt ⁻¹' (pt '' O) = O := preimage_image_eq _ OnePoint.coe_injective
      show restrictField (win (H ∩ pt ⁻¹' (pt '' O))) g = restrictField (win (H ∩ pt ⁻¹' (pt '' O))) h
      rw [e]; exact hag.restr hO
  · intro s t ht hexp b
    have h0 : (value ((Z s).part 0 t).start).im = 0 := by
      rw [N1_1J.part_start]
      have h1 : (Z s).run 0 = X.finish := (hZ.1.1 s).2.1
      rw [h1, hXf]; exact rfl
    have hfin : ((Z s).part 0 t).finish ∈ X.trace ∪ Z.rim := by
      rw [N1_1J.part_finish]
      have h1 : (Z s).run t ∈ (Z s).trace := ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
      exact Or.inr (by cases s; exacts [Or.inl h1, Or.inr h1])
    obtain ⟨y, hy, e⟩ := hE _ hfin
    obtain ⟨ζ, hζ, hζ'⟩ := hexp.2.1
    have hz : 0 < ζ.im := hζ
    have h2 : coverOut v ((Z s).part 0 t).finish = pt (cv v (value ((Z s).part 0 t).finish)) := by rw [← hζ']; exact cv_pt hv hz
    have h3 : coverOut v ((Z s).part 0 t).finish = exchange (pt y) := by rw [← e]; rfl
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [h2, N17_2Ends.exchange_pt_zero] at h3
      exact OnePoint.coe_ne_infty _ h3
    rw [h2, N33_1Fin.exchange_pt hy0] at h3
    have h4 : cv v (value ((Z s).part 0 t).finish) = -y⁻¹ := OnePoint.coe_injective h3
    have h5 : cv v (value ((Z s).part 0 t).finish) ∈ {z : ℂ | z ≠ 0 ∧ -z⁻¹ ∈ O} := by
      rw [h4]
      exact ⟨neg_ne_zero.2 (inv_ne_zero hy0), by rw [inv_neg, inv_inv, neg_neg]; exact hy⟩
    have hO' := inv_open hO
    have h6 := hag.out hO (dual K)
    exact ⟨read_local hexp h0 hv hO' h5 h6, read_local hexp h0 hv hO' h5 h6.symm⟩

theorem plain_mk {a : OneCut} (ev : a.v = v) (h1 : a.separated) (h2 : Lift H (localCoord a.F) a.α)
    (h3 : a.suffixPath.map (roundIn a.v) = radialPath K .bare v h) (h4 : properShape K .bare v h (geometricBanks K .bare v h))
    (h5 : agreesNear (a.field K g) h (coverIn v '' ((fullLift K .bare v h).trace ∪ BankPair.rim (geometricBanks K .bare v h))))
    (h6 : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ((geometricBanks K .bare v h s).part 0 t).exposedTip →
      ∀ b, ((geometricBanks K .bare v h s).part 0 t).coverRead (dual K) v (centeredOut (dual K) (a.field K g)) b ↔
        ((geometricBanks K .bare v h s).part 0 t).coverRead (dual K) v (centeredOut (dual K) h) b) : plainMatch a K g h := by
  subst ev
  have e : coverTrace a.v (a.suffixPath.map (roundIn a.v)) = fullLift K .bare a.v h := by rw [h3]; rfl
  refine ⟨h1, h2, h3, h4, ?_, ?_, h6⟩
  · show BankPair.occupiedAt _ a.v (coverTrace a.v (a.suffixPath.map (roundIn a.v)))
    rw [e]; exact h4.2.2.2.2
  · show agreesNear _ _ (coverIn a.v '' ((coverTrace a.v (a.suffixPath.map (roundIn a.v))).trace ∪ _))
    rw [e]; exact h5

theorem trn_period (c : ℝ) : trn (2 * π - c) = trn (-c) := by
  unfold trn
  rw [show 2 * π - c = -c + 2 * π by ring, N36_2Fin.Rad.cis_add, N49_1Fin.cis_two_pi, mul_one]

variable {w : Word} {u : ℂ} {t : ℝ≥0} {ch : Pst → Chc}

/-- **`plainMatch` at the cut.** -/
theorem plain_of (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hR : N49_3Fin.Run (w.circular K u) (radialTarget K w u g))
    (hG : Gp (w.circular K u) t ((radialTarget K w u g).past t))
    (hS : (radialTarget K w u g).past t ∈ SS (w.circular K u) t (Ym (w.circular K u) t) (ch ((radialTarget K w u g).past t)))
    (hfar : ∃ ρ' : ℝ, 0 ≤ ρ' ∧ ρ' < (ch ((radialTarget K w u g).past t)).2.2.2.1 ∧ ∀ s, ((radialTarget K w u g).rest t).tip s ∈
      chO (ch ((radialTarget K w u g).past t)).1 ((bw (w.circular K u) t ((radialTarget K w u g).past t)).w +
        (ch ((radialTarget K w u g).past t)).1) '' Reg (ch ((radialTarget K w u g).past t)).2 ρ')
    (hpath : radialPath K .bare (vY (Ym (w.circular K u) t ((radialTarget K w u g).past t)))
        (HH K (w.circular K u) t (Ym (w.circular K u) t) ch ((radialTarget K w u g).past t, rst K w u t g)) =
      ((radialTarget K w u g).rest t).path.map (trn (tY t (Ym (w.circular K u) t) ((radialTarget K w u g).past t))))
    (hshape : properShape K .bare (vY (Ym (w.circular K u) t ((radialTarget K w u g).past t)))
      (HH K (w.circular K u) t (Ym (w.circular K u) t) ch ((radialTarget K w u g).past t, rst K w u t g))
      (geometricBanks K .bare (vY (Ym (w.circular K u) t ((radialTarget K w u g).past t)))
        (HH K (w.circular K u) t (Ym (w.circular K u) t) ch ((radialTarget K w u g).past t, rst K w u t g)))) :
    plainMatch (midCut (fusedAt K w g u) t) K g (HH K (w.circular K u) t (Ym (w.circular K u) t) ch ((radialTarget K w u g).past t, rst K w u t g)) := by
  obtain ⟨hleg, htot, -⟩ := N35_3.circular35 K w hK.1 hw u hu
  have hoff := N51_1Fin.circ_off w K u
  have hn : (w.circular K u).data ≠ [] := by rw [N35_3.circ_data]; simp
  have hpos := List.length_pos_of_ne_nil hn
  obtain ⟨hb, hbw, -⟩ := wd_past (K := K) hoff htot hn hG hS.1
  set r := radialTarget K w u g with hr
  set a := w.circular K u with ha
  set P := r.past t with hP
  set y := Ym a t P with hy
  set h' := HH K a t (Ym a t) ch (P, rst K w u t g) with hh
  have hgc := gap_two_pi hn hS
  have hq := SS_ok hS
  have hS' := hS
  obtain ⟨hC, hS1, hS2, -, hS4, -⟩ := hS'
  have hm := (hC 0 hpos).1
  have hM := (hC (lst a) (by unfold lst; omega)).2
  have hY : y ∈ Ioo 0 (2 * π) := ⟨hm.trans_le hS4.1, hS4.2.trans_lt hM⟩
  have hv := (vY_mem hY).1
  -- the cut
  have hW : P.1 t = r.W t := drv_past r t
  have eg : (midCut (fusedAt K w g u) t).gap = y := by
    show (r.V 0 t + r.V (lst a) t) / 2 - r.W t = _
    rw [hy]; unfold Ym; rw [gp_past, gp_past]; ring
  have eV : (midCut (fusedAt K w g u) t).V = r.W t + y := by
    rw [← eg]; show _ = r.W t + ((midCut (fusedAt K w g u) t).V - r.W t); ring
  have ev : (midCut (fusedAt K w g u) t).v = vY y := by
    show cis ((fullTurn - (midCut (fusedAt K w g u) t).gap) / 2) = _
    rw [eg]; rfl
  have hCu : Cu (midCut (fusedAt K w g u) t) :=
    ⟨by show (midCut (fusedAt K w g u) t).gap ∈ _; rw [eg]; exact hY, hu, hR.whole.cont, hR.gen.gen0 t⟩
  have hc₀ : tY t (Ym a t) P = 2 * π - (r.W t + y) := by unfold tY; rw [hW]
  -- the path
  have hWh : Whole ((midCut (fusedAt K w g u) t).r.rest (midCut (fusedAt K w g u) t).t) := by
    have h1 := N61_2Fin.whole_rest hR.whole hR.gen t
    exact ⟨h1.life, h1.valid, h1.lim, h1.cont⟩
  have hY1 : (midCut (fusedAt K w g u) t).suffixPath.map (roundIn (midCut (fusedAt K w g u) t).v) = radialPath K .bare (vY y) h' := by
    rw [suffix_eq hCu hWh, hpath, eV, hc₀, trn_period]; rfl
  -- the fields
  have hf : (midCut (fusedAt K w g u) t).field K g = Uq K (vY y) (tY t (Ym a t) P) (rst K w u t g).2 := by
    rw [N49_1Fin.field_hF hCu K g, ev, eV, hc₀]; rfl
  have hcor : corr K a t (Ym a t) (ch P) P = regular dWin (dlt K (ch P).1 (bw a t P) (pw K t (Ym a t) P) (ch P).2) := ite_eq_left hS
  have hh2 : h' = Uq K (vY y) (tY t (Ym a t) P) ((rst K w u t g).2 - regular dWin (dlt K (ch P).1 (bw a t P) (pw K t (Ym a t) P) (ch P).2)) := by
    rw [hh, HH_eq hY, hcor]; rfl
  obtain ⟨ρ', hρ0, hρ, hfar⟩ := hfar
  have hag := ag_ov (K := K) (b := bw a t P) (b' := pw K t (Ym a t) P) (c₀ := tY t (Ym a t) P) hv hgc hq rfl (rst K w u t g).2
  rw [← hf, ← hh2] at hag
  have hsh := hshape
  obtain ⟨s1, s2, -, -, s5⟩ := hsh
  have hA : ∀ x ∈ (radialPath K .bare (vY y) h').trace, ∃ z ∈ Ov (ch P).1 ((bw a t P).w + (ch P).1) (tY t (Ym a t) P) (ch P).2 (vY y), diskToHalf (vY y) x = pt z := by
    intro x hx
    rw [hpath, map_trace (trn_cont _).continuousOn] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨ζ, hζ, rfl⟩ := path_mem (N61_2Fin.whole_rest hR.whole hR.gen t) (creg_compact hgc hq).isClosed hfar hx
    obtain ⟨h1, h2⟩ := mem_ov (c₀ := tY t (Ym a t) P) hv ⟨hS1, hS2⟩ hm hM hq hρ.le hS4 (by unfold tY; rw [hbw]; ring) hζ
    exact ⟨_, h2, h1⟩
  obtain ⟨n1, n2⟩ := near_lift hv (ov_open hq) hag s1 s5.1 s2 hA
  exact plain_mk ev hCu.sep hCu.lift hY1 hshape n1 n2

end IGBlueprint.Lib.N61_3Fin
