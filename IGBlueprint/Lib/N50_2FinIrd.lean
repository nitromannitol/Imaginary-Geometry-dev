import IGBlueprint.Lib.N48_2FinMrk
import IGBlueprint.Lib.N48_3FinCelRec

/-!
# Node 50.2, `InnStep`: the piece and its boundary data with labels which are not dyadic

The marks `i` and `m` of the list `q` may be any two points; all other points of the list are dyadic (`Mxd`). `ir_ord`, `ir_aa`, `ir_chart` are `rs_ord`,
`rs_aa`, `chart_rec` of 48.2 for such lists: an order relation "after `m`" which contains `q i` or `q m` is false on the event. `ir_rr`: the boundary data are
read from the rays and the field outside the domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp Good Ker Reads gfld recd Seen On sideStep measStep codeStep confineStep kernelStep curve_read side_read on_known)
open IGBlueprint.Lib.N34_5Fin hiding rec_ac
open IGBlueprint.Lib.N36_2Fin (swp)
open IGBlueprint.Lib.N48_2Fin

/-- All points of the list but the marks `i` and `m` are dyadic. -/
def Mxd (q : ℕ → ℂ) (i m : ℕ) : Prop := ∀ a, q a ∈ dyadicSeeds ⊤ ∨ q a = q i ∨ q a = q m

variable {K : ℝ} {G : HGraph} {F : WPField (sd (dual K)).r → PlaneRay} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray}

/-- A code of the walls. -/
def en (w : Walls) : N28_2Fin.RayStd × N28_2Fin.RayStd := (N28_2Fin.encR w.1, N28_2Fin.encR w.2)
theorem en_meas : Measurable en := (N28_2Fin.measurable_encR.comp measurable_fst).prodMk (N28_2Fin.measurable_encR.comp measurable_snd)

/-- Walls which are rays with codes. -/
def Cdg (w : Walls) : Prop := (∀ n, w.1 n ∈ N22_1Fin.Good) ∧ ∀ n, w.2 n ∈ N22_1Fin.Good

theorem en_inj {w w' : Walls} (h : Cdg w) (h' : Cdg w') (e : en w = en w') : w = w' := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine Prod.ext ?_ ?_
  · have := congrArg N28_2Fin.decR e1
    rwa [N28_2Fin.decR_encR h.1, N28_2Fin.decR_encR h'.1] at this
  · have := congrArg N28_2Fin.decR e2
    rwa [N28_2Fin.decR_encR h.2, N28_2Fin.decR_encR h'.2] at this

theorem ir_std (b i m : ℕ) : N22_1Fin.StdAe (PE K b q L R i m) := by
  obtain ⟨S, x, y, c, d, h1, h2, h3⟩ := N32_3Fin.std_plaw (dual K)
  exact ⟨S, x, y, c, d, h1, h2, (pe_ac' (K := K) (q := q) (L := L) (R := R) b i m).ae_le h3⟩

variable (E : Env K G F q L R) {i m : ℕ} {Y : Type} [MeasurableSpace Y] {Q : PlaneField → Y}
include E

variable (hQ : Reads (plaw (sd (dual K))) Q (rc K F q L R i m))
include hQ

/-- **The order of the marks after `m`.** -/
theorem ir_ord (hq : Mxd q i m) (b a a' : ℕ) : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q)
    fun h => decide ((ctr (dual K) h).through (q m) < (ctr (dual K) h).through (q a) ∧ (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (q a')) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  have triv : (∀ᵐ h ∂PE K b q L R i m, ¬ ((ctr (dual K) h).through (q m) < (ctr (dual K) h).through (q a) ∧
      (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (q a'))) → Recovers (PE K b q L R i m) (Zr K G b q L R i m Q)
      fun h => decide ((ctr (dual K) h).through (q m) < (ctr (dual K) h).through (q a) ∧ (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (q a')) := fun h =>
    ⟨(E.zr_meas hQ b).mono_ac hac, fun _ => false, measurable_const, h.mono fun h h1 => (decide_eq_false h1).symm⟩
  rcases hq a with ha | ha | ha
  rotate_left
  · exact triv ((E.pe_sc b i m).mono fun h S h1 => by rw [ha] at h1; exact lt_asymm S.lt h1.1)
  · exact triv (ae_of_all _ fun h h1 => by rw [ha] at h1; exact lt_irrefl _ h1.1)
  rcases hq a' with ha' | ha' | ha'
  rotate_left
  · exact triv ((E.pe_sc b i m).mono fun h S h1 => by rw [ha'] at h1; exact lt_asymm S.lt (h1.1.trans h1.2))
  · exact triv (ae_of_all _ fun h h1 => by rw [ha'] at h1; exact lt_asymm h1.1 h1.2)
  have h1 : Recovers (plaw (sd (dual K))) (wal L R m) fun h => (ctr (dual K) h).openSide (q m) .right :=
    side_read E.flow E.ver ((E.base m).left m).2 ((E.base m).right m).2 sideStep measStep kernelStep .right
  have h2 := cut_rec ((E.zr_meas hQ b).mono_ac hac) (rec_ac (N30_4Fin.Recovers.pair (E.wal_m hQ) (E.gi_rec hQ)) hac)
    (rec_ac (N30_4Fin.Recovers.trans (E.wal_m hQ) h1) hac) ((E.dw_out b i m).mono fun h h => h.2.1)
  have h3 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q)
      (Seen (recd (L m) (R m)) (fun h => (ctr (dual K) h).openSide (q m) .right) (gfld (dual K) (L m))) := by
    refine N30_4Fin.Recovers.trans h2 ⟨(by obtain ⟨a1, f, hf, hfe⟩ := h2; exact (hf.comp_aemeasurable a1).congr hfe),
      fun p => (p.1.1, N48_1Fin.patchUp (fun n => (n : ℝ) * (sd (dual K)).r) (p.1.2, p.2)),
      (measurable_fst.comp measurable_fst).prodMk ((N48_1Fin.meas_patchUp _).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)), ae_of_all _ fun h => ?_⟩
    refine Prod.ext rfl ?_
    show (⟨_, shift (restrictField _ (shift h (((L i h).groundIndex : ℝ) * (sd (dual K)).r))) (((L m h).groundIndex - (L i h).groundIndex : ℤ) * (sd (dual K)).r)⟩ : Patch) =
      ⟨_, restrictField _ (shift h (((L m h).groundIndex : ℝ) * (sd (dual K)).r))⟩
    congr 1
    refine (N25_2.restrictField_shift _ _).symm.trans (congrArg _ ?_)
    rw [N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  have h5 := (curve_read E.flow E.ver ((E.base m).left m).2 ((E.base m).right m).2 sideStep measStep codeStep confineStep N32_3FinSp.splitStep kernelStep .right).1
  have h4 := (N32_3Fin.known_iff_recovers h5).1 (on_known E.flow E.ver ((E.base m).left m).2 ((E.base m).right m).2 sideStep measStep confineStep
    N32_3FinSp.splitStep kernelStep .right ha ha')
  refine N30_4Fin.Recovers.trans h3 (rec_ac (N32_3Fin.recovers_ae h4 (ae_of_all _ fun _ => rfl) ?_) hac)
  filter_upwards [E.good m] with h g
  refine decide_eq_decide.2 ?_
  have hs : ∀ {x : ℂ}, x ∈ dyadicSeeds ⊤ → x ∈ N32_3Fin.seeds (q m) := fun hx => N32_3Fin.dy_sub _ hx
  exact and_congr (g.full.thru.lt _ Good.mem_z _ (hs ha)) (g.full.thru.lt _ (hs ha) _ (hs ha'))

/-- The code of the walls of the mark `i`. -/
theorem ir_wal (b : ℕ) : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) fun h => en (wal L R i h) := by
  obtain ⟨a1, f, hf, hfe⟩ := rec_ac (N30_4Fin.Recovers.trans (E.zr_q hQ b) (E.wal_i hQ)) (pe_ac' (K := K) (q := q) (L := L) (R := R) b i m)
  exact ⟨a1, en ∘ f, en_meas.comp hf, hfe.mono fun h h1 => congrArg en h1⟩

/-- **The piece.** -/
theorem ir_aa (hq : Mxd q i m) (b : ℕ) : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (AA K G b q L R i m) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  let od' : PlaneField → ℕ → ℕ → Bool := fun h a a' =>
    decide ((ctr (dual K) h).through (q m) < (ctr (dual K) h).through (q a) ∧ (ctr (dual K) h).through (q a) < (ctr (dual K) h).through (q a'))
  have hZ := (E.zr_meas hQ b).mono_ac hac
  have r1 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) od' :=
    N30_4FinJoi.recovers_pi hZ fun a => N30_4FinJoi.recovers_pi hZ fun a' => ir_ord E hQ hq b a a'
  have r3 := N30_4Fin.Recovers.pair (ir_wal E hQ b) r1
  have hX : AEMeasurable (fun h => (en (wal L R i h), od' h)) (PE K b q L R i m) := by
    obtain ⟨a1, g, hg, hge⟩ := r3
    exact (hg.comp_aemeasurable a1).congr hge
  refine N30_4Fin.Recovers.trans r3 (N32_3Fin.recovers_std (ir_std b i m) hX (E.aa_meas b i m)
    (D := {h | Sc (dual K) q (q b) (L · h) (R · h) (ctr (dual K) h) i m (lE K b q L R i h) (cB K G b q L R i h) (lb (lE K b q L R i h) (q i) (q m)) ∧
      Cdg (wal L R i h)}) ?_ ?_)
  · filter_upwards [E.pe_sc b i m, hac.ae_le (E.wal_good i)] with h a1 a2 using ⟨a1, a2⟩
  · rintro x ⟨S, x3⟩ y ⟨S₁, y3⟩ hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
    have hl := lE_eq (K := K) (b := b) (q := q) (en_inj x3 y3 e1)
    have hC : ∀ a a', ((ctr (dual K) x).through (q m) < (ctr (dual K) x).through (q a) ∧ (ctr (dual K) x).through (q a) < (ctr (dual K) x).through (q a')) ↔
        ((ctr (dual K) y).through (q m) < (ctr (dual K) y).through (q a) ∧ (ctr (dual K) y).through (q a) < (ctr (dual K) y).through (q a')) := fun a a' =>
      decide_eq_decide.1 (congrFun (congrFun e2 a) a')
    have later : ∀ {L' R' : ℕ → Ray} {c : Contour}, Geo (dual K) q L' R' c → ∀ a, ∃ a', c.through (q a) < c.through (q a') := fun {L' R' c} G₀ a => by
      obtain ⟨e, e', W, F₀, -, -⟩ := G₀.world
      obtain ⟨u, -, w, ⟨a', rfl⟩, -, -, -, h⟩ := farStep _ e e' _ W (range q) subset_rfl S.sites.dense.1 (q a) (mem_range_self a) 0
      exact ⟨a', (F₀.thru.lt _ (mem_range_self a) _ (mem_range_self a')).1 h⟩
    unfold AA
    rw [← hl] at S₁ ⊢
    refine piece_eq S S₁ (fun a _ => ⟨fun h => ?_, fun h => ?_⟩) fun a ha a' ha' => ?_
    · obtain ⟨a', h1⟩ := later S.geo a
      exact ((hC a a').1 ⟨h, h1⟩).1
    · obtain ⟨a', h1⟩ := later S₁.geo a
      exact ((hC a a').2 ⟨h, h1⟩).1
    · exact ⟨fun h => ((hC a' a).1 ⟨ha'.2, h⟩).2, fun h => by
        obtain ⟨a'', h1⟩ := later S.geo a'
        exact ((hC a' a).2 ⟨((hC a' a'').1 ⟨ha'.2, h1⟩).1, h⟩).2⟩

/-- **A variable which is determined by the walls and the piece.** -/
theorem ir_chart (hq : Mxd q i m) (b : ℕ) {T : Type} [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] {f : PlaneField → T}
    (hf : AEMeasurable f (PE K b q L R i m)) (h : ∀ x y, lE K b q L R i x = lE K b q L R i y → AA K G b q L R i m x = AA K G b q L R i m y → f x = f y) :
    Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) f := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  have r3 := N30_4Fin.Recovers.pair (ir_wal E hQ b) (ir_aa E hQ hq b)
  have hX : AEMeasurable (fun h => (en (wal L R i h), AA K G b q L R i m h)) (PE K b q L R i m) := by
    obtain ⟨a1, g, hg, hge⟩ := r3
    exact (hg.comp_aemeasurable a1).congr hge
  refine N30_4Fin.Recovers.trans r3 (N32_3Fin.recovers_std (ir_std b i m) hX hf (D := {h | Cdg (wal L R i h)}) (hac.ae_le (E.wal_good i)) ?_)
  rintro x x3 y y3 hxy
  obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
  exact h x y (lE_eq (en_inj x3 y3 e1)) e2

/-- The code of the walls of the mark `m`. -/
theorem ir_wam (b : ℕ) : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) fun h => en (wal L R m h) := by
  obtain ⟨a1, f, hf, hfe⟩ := rec_ac (N30_4Fin.Recovers.trans (E.zr_q hQ b) (E.wal_m hQ)) (pe_ac' (K := K) (q := q) (L := L) (R := R) b i m)
  exact ⟨a1, en ∘ f, en_meas.comp hf, hfe.mono fun h h1 => congrArg en h1⟩

/-- **The boundary data.** -/
theorem ir_rr (hq : Mxd q i m) (b : ℕ) (hR : AEMeasurable (RR K G b q L R i m) (PE K b q L R i m)) :
    Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (RR K G b q L R i m) := by
  have hac := pe_ac' (K := K) (q := q) (L := L) (R := R) b i m
  have := E.prob
  -- the walls for the exchanged colors
  have r1 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) fun h => en (wal L R m (swp (dual K) h)) := by
    obtain ⟨a1, f, hf, hfe⟩ := rec_ac (N30_4Fin.Recovers.trans (E.zr_q hQ b) (N48_3Fin.wsw_rec E hQ)) hac
    exact ⟨a1, en ∘ f, en_meas.comp hf, hfe.mono fun h h1 => congrArg en h1⟩
  -- the difference of the indices
  have r2 : Recovers (PE K b q L R i m) (Zr K G b q L R i m Q) (i0 L R i m) := by
    obtain ⟨D, h1, h2⟩ := E.det_rec i i m
    have m1 : AEMeasurable (fun h => (R m h).groundIndex) (plaw (sd (dual K))) :=
      N48_1Fin.ground_aem ((E.base b).right m).1.aemeasurable ((E.good m).mono fun h g => ⟨_, g.right.choose, g.world.nR _ Good.mem_z, g.right.choose_spec⟩)
    have m2 : AEMeasurable (fun h => (L i h).groundIndex) (plaw (sd (dual K))) :=
      N48_1Fin.ground_aem ((E.base b).left i).1.aemeasurable ((E.good i).mono fun h g => ⟨_, g.left.choose, g.world.nL _ Good.mem_z, g.left.choose_spec⟩)
    refine rec_ac (N30_4Fin.Recovers.trans (E.zr_q hQ b) (E.q_det hQ measurable_id measurable_id (fun _ => rfl) (m2.sub m1) h1 fun x hx y hy h => ?_)) hac
    have := (h2 x hx y hy h).2.1.2
    show (L i x).groundIndex - (R m x).groundIndex = (L i y).groundIndex - (R m y).groundIndex
    omega
  have r3 := N30_4Fin.Recovers.pair (N30_4Fin.Recovers.pair (ir_wal E hQ b) r1) (N30_4Fin.Recovers.pair r2 (ir_aa E hQ hq b))
  have hX : AEMeasurable (fun h => ((en (wal L R i h), en (wal L R m (swp (dual K) h))), i0 L R i m h, AA K G b q L R i m h)) (PE K b q L R i m) := by
    obtain ⟨a1, g, hg, hge⟩ := r3
    exact (hg.comp_aemeasurable a1).congr hge
  refine N30_4Fin.Recovers.trans r3 (N32_3Fin.recovers_std (ir_std b i m) hX hR
    (D := {h | h ∈ EE K b q L R i m ∧ Cdg (wal L R i h) ∧ Cdg (wal L R m (swp (dual K) h))}) ?_ ?_)
  · filter_upwards [E.pe_mem b i m, hac.ae_le (E.wal_good i), hac.ae_le ((N48_3Fin.mp_swp E).quasiMeasurePreserving.ae (E.wal_good m))] with h a1 a2 a3
      using ⟨a1, a2, a3⟩
  · rintro x ⟨ex, x1, x2⟩ y ⟨ey, y1, y2⟩ hxy
    obtain ⟨e1, e2⟩ := Prod.mk.inj hxy
    obtain ⟨e3, e4⟩ := Prod.mk.inj e1
    obtain ⟨h0, hA⟩ := Prod.mk.inj e2
    have w2 := en_inj x2 y2 e4
    have hl := lE_eq (K := K) (b := b) (q := q) (en_inj x1 y1 e3)
    have hD : Dw K G b q L R i m x = Dw K G b q L R i m y := by
      unfold Dw; rw [ite_eq_left ex, ite_eq_left ey, hl, hA]
    have hi : ix K G b q L R i m x = ix K G b q L R i m y := by unfold ix; rw [hD]
    have hp : N48_2Fin.lp K G b q L R i m x = N48_2Fin.lp K G b q L R i m y := by
      unfold N48_2Fin.lp; rw [hi]
      show diskAt _ _ _ _ = diskAt _ _ _ _
      rw [w2]
    have hb : bb K G b q L R i m x = bb K G b q L R i m y := by unfold bb; rw [hl, hp, hA]
    have ha : al K G b q L R i m x = al K G b q L R i m y := by unfold al; rw [hl, hp, hA, hb]
    have hW : Wn K G b q L R i m x = Wn K G b q L R i m y := by unfold Wn xe; rw [hb, ha, h0, hA]
    unfold RR xe; rw [hW, hA]

end IGBlueprint.Lib.N50_2Fin
