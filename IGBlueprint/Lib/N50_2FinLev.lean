import IGBlueprint.Lib.N50_2FinTip
import IGBlueprint.Lib.N50_2FinMon
import IGBlueprint.Lib.N36_2FinMrp

/-!
# Node 50.2: the two projections change at the same times

`Lev`: after the last time `r₁` of the chord of the lower disk at the label, the filling of the lower disk is the filling `P` of the upper disk, on the
clock `m`, and the projection of the first one to the closing end changes exactly when the projection of the second one to the target `u` changes:
both are read from the component of `u` in the future of the contour. `lev_det`: this holds for each clean host.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N34_5Fin (wls Geo Sites)
open IGBlueprint.Lib.N36_2Fin (Sv Past Prj Lnk fw vis rm rm_sub rm_open rm_anti rm_enter usr usr_mem usr_inv usr_lt usr_cont tm exists_cell isClosed_past)

local notation "I" => unitInterval

/-- The filling of the upper disk. -/
abbrev upF (d : Host) : Curve := d.C.traversalOf d.z (d.c.side d.z .right)

/-- **The two fillings on the common disk.** -/
structure Lev (d : Host) (Q Q' : ℝ → ℝ) (r₁ m₁ : ℝ) (m : ℝ → ℝ) : Prop where
  clk : Mon m r₁ 1 0 m₁
  lt : r₁ < 1
  strict : StrictMonoOn m (Icc r₁ 1)
  bef : ∀ x ∈ Icc r₁ 1, m x < (upF d).firstTime {pt d.q}
  run : ∀ x ∈ Icc r₁ 1, d.inC ((upF d).run (m x)) = d.inV ((pairedFill d.K d.v).run x)
  lvl : ∀ x ∈ Icc r₁ 1, ∀ y ∈ Icc r₁ 1, Q x = Q y ↔ Q' (m x) = Q' (m y)

variable {d : Host} {Q Q' : ℝ → ℝ} {θ : I → ℝ} {s r₁ : I} {q : ℕ → ℂ} {L R : ℕ → Ray} {a b : ℕ} {β : Curve}

theorem lev_det (M : Mk d q L R a b) (hc : d.clean) (S : Site d) (B : Blo d Q θ) (C : Cfg d Q θ s) (T : Tip d Q θ s r₁) {g : I → I}
    (N : Lnk (upF d) d.inC (fw d.c d.z) (vis d.C d.z) g) (P' : Prj (upF d) β (pt d.q) ((upF d).firstTime {pt d.q}) Q') :
    ∃ m₁ m, Lev d Q Q' r₁ m₁ m := by
  set t₀ := d.c.through d.z with ht₀
  set P := upF d with hP
  set A := pairedFill d.K d.v with hA
  set θ' : ℝ → ℝ := fun x => θ (projIcc 0 1 zero_le_one x) with hθ'
  have hr1 : (r₁ : ℝ) < 1 := T.lt
  have hsub : ∀ {x : ℝ}, x ∈ Icc (r₁ : ℝ) 1 → x ∈ I := fun hx => ⟨r₁.2.1.trans hx.1, hx.2⟩
  have e1 : ∀ {x : ℝ} (hx : x ∈ I), θ' x = θ ⟨x, hx⟩ := fun hx => by show θ (projIcc 0 1 zero_le_one _) = _; rw [projIcc_of_mem _ hx]
  have hθs : StrictMonoOn θ' (Icc (r₁ : ℝ) 1) := fun x hx y hy hxy => by
    rw [e1 (hsub hx), e1 (hsub hy)]; exact B.blk.mono (show (⟨x, hsub hx⟩ : I) < ⟨y, hsub hy⟩ from hxy)
  have h0 : ∀ {x : ℝ}, x ∈ Icc (r₁ : ℝ) 1 → 0 ≤ θ' x - t₀ := fun {x} hx => by
    rw [e1 (hsub hx), show t₀ = θ s from C.th.symm]
    exact sub_nonneg.2 (B.blk.mono.monotone (T.le.trans (show r₁ ≤ ⟨x, hsub hx⟩ from hx.1)))
  have hθc : Continuous θ' := B.blk.cont.comp continuous_projIcc
  set w : ℝ → ℝ := fun x => usr (θ' x - t₀) with hw
  have hws : StrictMonoOn w (Icc (r₁ : ℝ) 1) := fun x hx y hy hxy => usr_lt (h0 hx) (sub_lt_sub_right (hθs hx hy hxy) _)
  have hwc : ContinuousOn w (Icc (r₁ : ℝ) 1) := fun x hx =>
    ((usr_cont (h0 hx)).comp (f := fun x => θ' x - t₀) (hθc.sub continuous_const).continuousAt).continuousWithinAt
  have Mw : Mon w r₁ 1 (w r₁) (w 1) := Mon.of_cont hws.monotoneOn hwc hr1.le
  -- the clock of the upper disk
  obtain ⟨v₁, hv₁⟩ := end_rng B C N
  have hg0 : (g 0 : ℝ) = w r₁ := by
    rw [(tip_a B C T N).2]; show _ = usr (θ' r₁ - t₀); rw [e1 r₁.2]
  have hg1 : (g v₁ : ℝ) = w 1 := by
    rw [hv₁]; show _ = usr (θ' 1 - t₀); rw [e1 ⟨zero_le_one, le_rfl⟩]; rfl
  set g' : ℝ → ℝ := fun v => g (projIcc 0 1 zero_le_one v) with hg'
  have e2 : ∀ {x : ℝ} (hx : x ∈ I), g' x = g ⟨x, hx⟩ := fun hx => by
    show ((g (projIcc 0 1 zero_le_one _) : I) : ℝ) = _; rw [projIcc_of_mem _ hx]
  have hvI : ∀ {x : ℝ}, x ∈ Icc (0:ℝ) v₁ → x ∈ I := fun hx => ⟨hx.1, hx.2.trans v₁.2.2⟩
  have hgs : StrictMonoOn g' (Icc 0 v₁) := fun x hx y hy hxy => by
    rw [e2 (hvI hx), e2 (hvI hy)]; exact N.mono (show (⟨x, hvI hx⟩ : I) < ⟨y, hvI hy⟩ from hxy)
  have Mg : Mon g' 0 v₁ (w r₁) (w 1) := by
    have := Mon.of_cont hgs.monotoneOn (continuous_subtype_val.comp (N.cont.comp continuous_projIcc)).continuousOn v₁.2.1
    rwa [e2 ⟨le_rfl, zero_le_one⟩, e2 v₁.2, show g ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = g 0 from rfl, hg0, show g ⟨v₁, v₁.2⟩ = g v₁ from rfl, hg1] at this
  obtain ⟨κ, Mκ, hκs, hκ⟩ := Mg.inv hgs
  set m : ℝ → ℝ := κ ∘ w with hm
  have Mm : Mon m r₁ 1 0 v₁ := Mw.comp Mκ
  have hms : StrictMonoOn m (Icc (r₁ : ℝ) 1) := fun x hx y hy hxy => hκs (Mw.maps x hx) (Mw.maps y hy) (hws hx hy hxy)
  have hgm : ∀ {x : ℝ} (hx : x ∈ Icc (r₁ : ℝ) 1), (g ⟨m x, hvI (Mm.maps x hx)⟩ : ℝ) = w x := fun {x} hx => by
    obtain ⟨v, hv, e⟩ := Mg.surj _ (Mw.maps x hx)
    have h1 : m x = v := by show κ (w x) = v; rw [← e]; exact hκ v hv
    rw [← e2, h1, e]
  have hw1 : ∀ {x : ℝ}, x ∈ Icc (r₁ : ℝ) 1 → w x < 1 := fun hx => (usr_mem (h0 hx)).2
  have htm : ∀ {x : ℝ} (hx : x ∈ Icc (r₁ : ℝ) 1), tm d.c d.z (g ⟨m x, hvI (Mm.maps x hx)⟩) = θ' x := fun {x} hx => by
    unfold tm; rw [hgm hx]; show t₀ + usr (θ' x - t₀) / (1 - usr (θ' x - t₀)) = _
    rw [usr_inv (h0 hx), add_sub_cancel]
  have hrun : ∀ x ∈ Icc (r₁ : ℝ) 1, d.inC (P.run (m x)) = d.inV (A.run x) := fun x hx => by
    have h1 := N.eq ⟨m x, hvI (Mm.maps x hx)⟩
    refine h1.trans ?_
    have h2 := C.img ⟨x, hsub hx⟩
    refine Eq.trans ?_ h2.symm
    unfold fw
    rw [ite_eq_left (by rw [hgm hx]; exact hw1 hx)]
    have h3 := htm hx
    unfold tm at h3
    rw [h3, e1 (hsub hx)]
  -- the target is not visited
  have hη : ∀ t, d.c.η t = d.u ↔ t = d.c.through d.u := fun t => by
    have := N36_2Fin.eta_iff M.geo b t; rwa [M.u] at this
  have hθu : ∀ {x : ℝ}, x ∈ Icc (r₁ : ℝ) 1 → θ' x < d.c.through d.u := fun {x} hx => by
    have := B.blk.lt ⟨x, hsub hx⟩
    rwa [trc_through, ← e1 (hsub hx)] at this
  have hun : ∀ {t}, t < d.c.through d.u → d.u ∉ d.c.η '' Iic t := fun {t} ht => by
    rintro ⟨x, hx, e⟩
    exact absurd ((hη x).1 e ▸ hx : d.c.through d.u ≤ t) (not_le.2 ht)
  have hus : ∀ {t}, t < d.c.through d.u → d.u ∈ rm d.c d.u t := fun ht => mem_connectedComponentIn (hun ht)
  have hbef : ∀ x ∈ Icc (r₁ : ℝ) 1, m x < P.firstTime {pt d.q} := fun x hx => by
    by_contra hn
    have hle := not_lt.1 hn
    set τ := P.firstTime {pt d.q} with hτ
    have hτI : τ ∈ I := ⟨P'.pos.le, P'.le⟩
    have h1 := N.eq ⟨τ, hτI⟩
    rw [show P.run ((⟨τ, hτI⟩ : I) : ℝ) = pt d.q from P'.at_, S.q_eq] at h1
    have h2 : (g ⟨τ, hτI⟩ : ℝ) ≤ w x := by rw [← hgm hx]; exact N.mono.monotone (show (⟨τ, hτI⟩ : I) ≤ ⟨m x, _⟩ from hle)
    unfold fw at h1
    rw [ite_eq_left (h2.trans_lt (hw1 hx))] at h1
    have h3 := (hη _).1 (OnePoint.coe_injective h1).symm
    have h4 : (g ⟨τ, hτI⟩ : ℝ) / (1 - g ⟨τ, hτI⟩) ≤ w x / (1 - w x) := by
      rcases h2.eq_or_lt with e | h
      · rw [e]
      · exact (N33_1FinHo.tm_lt h (hw1 hx)).le
    rw [show w x / (1 - w x) = θ' x - t₀ from usr_inv (h0 hx)] at h4
    have := hθu hx
    linarith
  -- the survivors in the upper disk
  have hC : IsUniformization d.inC half (vis d.C d.z) := by
    have := (N36_2Fin.disk_data M.geo (i := a) (l := d.C) (by rw [M.wz]; exact hc.2.1)).1.1
    rw [M.z] at this; exact this
  have svC : ∀ {x : ℝ} (hx : x ∈ Icc (r₁ : ℝ) 1), ∀ p ∈ half, ∀ v, d.inC p = pt v → (p ∈ Sv (Past P (m x)) (pt d.q) ↔ v ∈ rm d.c d.u (θ' x)) :=
    fun {x} hx p hp v hv => by
    have hN := N
    have hwin := C.win
    have key := @N36_2Fin.sv_disk
    have h1 : (d.C.traversalOf (q a) (d.c.side (q a) .right)) = P := by rw [M.z]
    have K1 : Lnk (N36_2Fin.tvl d.c q a d.C) (d.C.chartAt (q a)) (fw d.c (q a)) (vis d.C (q a)) g := by
      show Lnk (d.C.traversalOf (q a) (d.c.side (q a) .right)) _ _ _ _
      rw [M.z]; exact N
    have h2 := N36_2Fin.sv_disk (c := d.c) (q := q) (i := a) (l := d.C) (u := d.u) (y := d.q) K1 (by rw [M.z]; exact hC) (by rw [M.z]; exact C.win)
      ⟨S.q_mem, by rw [M.z]; exact S.q_eq⟩ (s := ⟨m x, hvI (Mm.maps x hx)⟩) (by rw [hgm hx]; exact hw1 hx)
      (by rw [M.z, htm hx]; exact hus (hθu hx)) hp (w := v) (by rw [M.z]; exact hv)
    rw [show N36_2Fin.tvl d.c q a d.C = P from h1, M.z, htm hx] at h2
    exact h2
  have svV : ∀ {x : ℝ} (hx : x ∈ Icc (r₁ : ℝ) 1), x < 1 → ∀ p ∈ half, (p ∈ Sv (Past A x) pole ↔ ∃ v ∈ rm d.c d.u (θ' x), d.inV p = pt v) :=
    fun {x} hx h1 p hp => by
    have := blo_surv B (r := ⟨x, hsub hx⟩) h1 hp
    rwa [← e1 (hsub hx)] at this
  have PV := B.cho.prj
  have hmI : ∀ {x : ℝ}, x ∈ Icc (r₁ : ℝ) 1 → m x ∈ Icc 0 (P.firstTime {pt d.q}) := fun hx => ⟨(Mm.maps _ hx).1, (hbef _ hx).le⟩
  have hsvh : ∀ {D : Set Sph} {y : Sph}, IsClosed D → y ∈ closure half → y ∉ D → Sv D y ⊆ half := fun h1 h2 h3 p hp =>
    ((exists_cell h1 h2 h3).sub hp).1
  have hpq : pt d.q ∈ closure half := subset_closure ⟨_, S.q_mem, rfl⟩
  have hpC : ∀ p ∈ half, ∃ v, d.inC p = pt v := fun p hp => by
    obtain ⟨v, -, e⟩ := hC.2.2.1.mapsTo hp; exact ⟨v, e.symm⟩
  have hrC : ∀ {x : ℝ}, x ∈ Icc (r₁ : ℝ) 1 → rm d.c d.u (θ' x) ⊆ points (d.C.window d.z) := fun hx => by
    rw [C.win]; exact rm_anti _ (by have := h0 hx; linarith)
  -- the main comparison
  have key : ∀ x ∈ Icc (r₁ : ℝ) 1, ∀ y ∈ Icc (r₁ : ℝ) 1, x < y → y < 1 → (Q x = Q y ↔ Q' (m x) = Q' (m y)) := by
    intro x hx y hy hxy hy1
    have hx1 := hxy.trans hy1
    rw [PV.inj x (hsub hx) y (hsub hy), P'.inj _ (hmI hx) _ (hmI hy)]
    have r1 : Sv (Past P (m x)) (pt d.q) = Sv (Past P (m y)) (pt d.q) ↔ rm d.c d.u (θ' x) = rm d.c d.u (θ' y) := by
      constructor
      · intro e
        have h1 : ∀ v ∈ points (d.C.window d.z), v ∈ rm d.c d.u (θ' x) ↔ v ∈ rm d.c d.u (θ' y) := fun v hv => by
          obtain ⟨p, hp, ep⟩ := hC.2.2.1.surjOn (⟨v, hv, rfl⟩ : pt v ∈ vis d.C d.z)
          rw [← svC hx p hp v ep, ← svC hy p hp v ep, e]
        exact Subset.antisymm (fun v hv => (h1 v (hrC hx hv)).1 hv) fun v hv => (h1 v (hrC hy hv)).2 hv
      · intro e
        ext p
        have h1 := hsvh (isClosed_past P (m x)) hpq (P'.not_mem (hbef x hx))
        have h2 := hsvh (isClosed_past P (m y)) hpq (P'.not_mem (hbef y hy))
        constructor
        · intro hp
          obtain ⟨v, hv⟩ := hpC p (h1 hp)
          rw [svC hy p (h1 hp) v hv, ← e, ← svC hx p (h1 hp) v hv]; exact hp
        · intro hp
          obtain ⟨v, hv⟩ := hpC p (h2 hp)
          rw [svC hx p (h2 hp) v hv, e, ← svC hy p (h2 hp) v hv]; exact hp
    rw [r1]
    have n1 := PV.not_mem hx1
    have n2 := PV.not_mem hy1
    constructor
    · intro e
      by_contra hne
      obtain ⟨t, t1, t2, t3⟩ := rm_enter (hθs hx hy hxy) (hun (hθu hy)) (Ne.symm hne)
      -- the filling of the lower disk is in the component before the time `y`
      have hO : IsOpen {z : I | d.c.η (θ z) ∈ rm d.c d.u (θ' x)} := (rm_open (N36_2Fin.contour_area M.geo) _ _).preimage ((cont_c B).comp B.blk.cont)
      obtain ⟨z, hz⟩ : t ∈ range θ := by
        have hoc := (isPreconnected_range B.blk.cont).ordConnected
        exact hoc.out (mem_range_self ⟨x, hsub hx⟩) (mem_range_self ⟨y, hsub hy⟩) ⟨by rw [← e1 (hsub hx)]; exact t1.le, by rw [← e1 (hsub hy)]; exact t2⟩
      have hzx : (⟨x, hsub hx⟩ : I) < z := B.blk.mono.lt_iff_lt.1 (by rw [← e1 (hsub hx), hz]; exact t1)
      have hzy : z ≤ ⟨y, hsub hy⟩ := B.blk.mono.le_iff_le.1 (by rw [← e1 (hsub hy), hz]; exact t2)
      obtain ⟨c', hc', hc2⟩ := exists_Ioc_subset_of_mem_nhds (hO.mem_nhds (by show d.c.η (θ z) ∈ rm d.c d.u (θ' x); rw [hz]; exact t3)) ⟨_, hzx⟩
      obtain ⟨p, p1, p2, p3⟩ := B.blk.dense (max c' ⟨x, hsub hx⟩) z (max_lt hc' hzx)
      have h1 : d.c.η (θ p) ∈ rm d.c d.u (θ' x) := hc2 ⟨(le_max_left _ _).trans_lt p1, p2.le⟩
      have h2 : A.run p ∈ Sv (Past A x) pole := (svV hx hx1 _ p3).2 ⟨_, h1, C.img p⟩
      rw [e] at h2
      exact ((exists_cell (isClosed_past A y) N1_1.pole_mem_closure_half n2).sub h2).2 ⟨p, ⟨p.2.1, (p2.le.trans hzy : p ≤ ⟨y, hsub hy⟩)⟩, rfl⟩
    · intro e
      ext p
      have h1 := hsvh (isClosed_past A x) N1_1.pole_mem_closure_half n1
      have h2 := hsvh (isClosed_past A y) N1_1.pole_mem_closure_half n2
      constructor
      · intro hp; rw [svV hy hy1 p (h1 hp), ← e, ← svV hx hx1 p (h1 hp)]; exact hp
      · intro hp; rw [svV hx hx1 p (h2 hp), e, ← svV hy hy1 p (h2 hp)]; exact hp
  have h1r : (1:ℝ) ∈ Icc (r₁ : ℝ) 1 := ⟨hr1.le, le_rfl⟩
  have last : ∀ x ∈ Icc (r₁ : ℝ) 1, x < 1 → Q x < Q 1 ∧ Q' (m x) < Q' (m 1) := by
    intro x hx hx1
    have hle := PV.mono (hsub hx) ⟨zero_le_one, le_rfl⟩ hx.2
    have h1 : Q x < Q 1 := lt_of_le_of_ne hle fun e => by
      have h2 := (PV.inj x (hsub hx) 1 ⟨zero_le_one, le_rfl⟩).1 e
      rw [N36_2Fin.sv_empty (C := Past A 1) ⟨1, ⟨zero_le_one, le_rfl⟩, PV.at_⟩] at h2
      exact (exists_cell (isClosed_past A x) N1_1.pole_mem_closure_half (PV.not_mem hx1)).nonempty.ne_empty h2
    refine ⟨h1, ?_⟩
    obtain ⟨y, hy, ey⟩ := intermediate_value_Icc hx.2 (PV.contQ.mono fun t ht => ⟨(hsub hx).1.trans ht.1, ht.2⟩) (show (Q x + Q 1) / 2 ∈ Icc (Q x) (Q 1) from ⟨by linarith, by linarith⟩)
    have hy1 : y < 1 := lt_of_le_of_ne hy.2 fun e => by rw [e] at ey; linarith
    have hxy : x < y := lt_of_le_of_ne hy.1 fun e => by rw [← e] at ey; linarith
    have hyr : y ∈ Icc (r₁ : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
    have h2 : Q' (m x) ≠ Q' (m y) := fun e => by
      have := (key x hx y hyr hxy hy1).2 e
      rw [ey] at this; linarith
    have h3 := P'.mono (hmI hx) (hmI hyr) (hms hx hyr hxy).le
    have h4 := P'.mono (hmI hyr) (hmI h1r) (hms hyr h1r hy1).le
    exact (lt_of_le_of_ne h3 h2).trans_le h4
  have key' : ∀ x ∈ Icc (r₁ : ℝ) 1, ∀ y ∈ Icc (r₁ : ℝ) 1, x < y → (Q x = Q y ↔ Q' (m x) = Q' (m y)) := fun x hx y hy hxy => by
    rcases hy.2.eq_or_lt with e | h
    · subst e
      obtain ⟨h1, h2⟩ := last x hx hxy
      exact iff_of_false h1.ne h2.ne
    · exact key x hx y hy hxy h
  refine ⟨v₁, m, Mm, hr1, hms, hbef, hrun, fun x hx y hy => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · exact key' x hx y hy h
  · rw [h]; exact iff_of_true rfl rfl
  · rw [eq_comm, key' y hy x hx h, eq_comm]

end IGBlueprint.Lib.N50_2Fin
