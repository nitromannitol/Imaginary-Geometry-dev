import IGBlueprint.Lib.N11_4RtwSwp
import IGBlueprint.Lib.N11_4RtwChg
import IGBlueprint.Lib.N11_4RtwTxt
import IGBlueprint.Lib.N11_4RdpAgr
import IGBlueprint.Lib.N11_4RdlArc
import IGBlueprint.Lib.N11_4RdmGeo
import IGBlueprint.Lib.N11_4RbaJoin
import IGBlueprint.Lib.N10_9MsFin

/-! # Node 11.4: the region after a path, and the site of an admissible chord

`reg_same`: two pairs of shields which match near an end have the same region there (for both ends). `site_of`: a chord with `OkAtA` and `PathIn`
is a `Site`, and its region is the region between the shields without the path. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real Classical

namespace IGBlueprint.Lib.N11_4Rtw
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4ProtectedStroke IGBlueprint.Lib.N11_4Rdm2
open IGBlueprint.R11w IGBlueprint.R11w.Redrawn IGBlueprint.R11w.Wall IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.N11_4Rdl
open IGBlueprint.Lib.N11_4Rgd (mcd)
open IGBlueprint.Lib.N13_1Fin (Stub)
open IGBlueprint.Lib.N11_4Rdp (strip_of shield_of)

/-- A point of the window which is off the closed half plane. -/
theorem exists_low (e : End) (h : ℝ) : ∃ l ∈ e.near h, l ∉ closure half := by
  set r := Real.exp (-h - 1) with hr
  have r0 : 0 < r := Real.exp_pos _
  refine ⟨e.turn (pt (-(r : ℂ) * I)), ?_, N11_4Rch.below_off e (by simp [r0])⟩
  show low (-h) (e.turn (e.turn (pt (-(r : ℂ) * I))))
  rw [N11_4Rch.turn_turn]
  refine Or.inr ⟨N15_1.pt_ne_pole _, ?_⟩
  show Real.log ‖-(r : ℂ) * I‖ < -h
  rw [norm_mul, norm_neg, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos r0, Real.log_exp]
  linarith

variable {S S' : Shields}

theorem reg_sub (hS : usable S) (hS' : usable S') {e : End} {h : ℝ}
    (hm : ∀ t : Side, OrderedMatch (e.near h) (t.select S.1 S.2) (t.select S'.1 S'.2)) {q : Sph} (hq : q ∈ reg S) (hZ : q ∈ e.near h) :
    q ∈ reg S' := by
  by_contra hn
  obtain ⟨l, lZ, lh⟩ := exists_low e h
  have off : ∀ {T : Shields}, usable T → l ∉ pair T := fun hT hl => lh (pair_sub hT hl)
  have qS : q ∉ pair S := disjoint_left.1 (reg_off hS) hq
  have qS' : q ∉ pair S' := fun h1 => qS (by
    rcases h1 with h1 | h1
    · exact Or.inl (N11_4Rdp.trace_match (hm .left) h1 hZ)
    · exact Or.inr (N11_4Rdp.trace_match (hm .right) h1 hZ))
  obtain ⟨E, cE, qE, lE, dE⟩ := outside hS' hn qS' lh
  choose σ hσ using hm
  let γ : unitInterval ⊕ unitInterval → Sph := Sum.elim (fun t => S'.1.rep (σ .left t)) (fun t => S'.2.rep (σ .right t))
  let γ' : unitInterval ⊕ unitInterval → Sph := Sum.elim S.1.rep S.2.rep
  have c1 : Continuous γ := (S'.1.rep.continuous.comp (σ .left).continuous).sumElim (S'.2.rep.continuous.comp (σ .right).continuous)
  have c2 : Continuous γ' := S.1.rep.continuous.sumElim S.2.rep.continuous
  have mem : ∀ (c : Curve) t, c.rep t ∈ c.trace := fun c t => N17_2Chart.rep_mem_trace c t
  have r1 : range γ ⊆ pair S' := by
    rintro _ ⟨x | x, rfl⟩
    exacts [Or.inl (mem _ _), Or.inr (mem _ _)]
  have r2 : range γ' = pair S := by
    have tr : ∀ c : Curve, range c.rep = c.trace := fun c => by
      ext z
      constructor
      · rintro ⟨t, rfl⟩; exact mem c t
      · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (N17_2Chart.run_coe c ⟨t, ht⟩).symm⟩
    rw [Sum.elim_range, tr, tr]; rfl
  have inj : ∀ {c : Curve}, c.Simple → ∀ {s t : unitInterval}, c.rep s = c.rep t → s = t := fun {c} hc {s t} he =>
    Subtype.ext (hc s.2 t.2 (by rw [N17_2Chart.run_coe, N17_2Chart.run_coe]; exact he))
  have m1 := hσ .left
  have m2 := hσ .right
  -- the ends of the shields
  have rz : ∀ c : Curve, c.rep 0 = c.start := fun c => (N17_2Chart.run_coe c 0).symm
  have ro : ∀ c : Curve, c.rep 1 = c.finish := fun c => (N17_2Chart.run_coe c 1).symm
  have cross : ∀ s t, S.1.rep s = S.2.rep t → S'.1.rep (σ .left s) = S'.2.rep (σ .right t) := fun s t he => by
    have z1 : (S.1.rep 0 = pt 0) ∧ S.2.rep 0 = pt 0 ∧ S'.1.rep 0 = pt 0 ∧ S'.2.rep 0 = pt 0 :=
      ⟨(rz _).trans hS.1.1, (rz _).trans hS.2.1.1, (rz _).trans hS'.1.1, (rz _).trans hS'.2.1.1⟩
    have z2 : (S.1.rep 1 = pole) ∧ S.2.rep 1 = pole ∧ S'.1.rep 1 = pole ∧ S'.2.rep 1 = pole :=
      ⟨(ro _).trans hS.1.2.1, (ro _).trans hS.2.1.2.1, (ro _).trans hS'.1.2.1, (ro _).trans hS'.2.1.2.1⟩
    rcases shields_meet hS (mem S.1 s) (he ▸ mem S.2 t) with h1 | h1
    · have s0 : s = 0 := inj hS.2.2.1 (h1.trans z1.1.symm)
      have t0 : t = 0 := inj hS.2.2.2.1 ((he.symm.trans h1).trans z1.2.1.symm)
      have b1 : σ .left 0 = 0 := (σ .left).map_bot
      have b2 : σ .right 0 = 0 := (σ .right).map_bot
      rw [s0, t0, b1, b2, z1.2.2.1, z1.2.2.2]
    · have s0 : s = 1 := inj hS.2.2.1 (h1.trans z2.1.symm)
      have t0 : t = 1 := inj hS.2.2.2.1 ((he.symm.trans h1).trans z2.2.1.symm)
      have b1 : σ .left 1 = 1 := (σ .left).map_top
      have b2 : σ .right 1 = 1 := (σ .right).map_top
      rw [s0, t0, b1, b2, z2.2.2.1, z2.2.2.2]
  have alt : ∀ {c d : Curve} {u : unitInterval ≃o unitInterval}, c.trace ⊆ closure half → d.trace ⊆ closure half →
      (∀ t, c.rep t ∈ e.near h ∨ d.rep (u t) ∈ e.near h → c.rep t = d.rep (u t)) → ∀ t,
      d.rep (u t) = c.rep t ∨ (d.rep (u t) ∈ closure half \ e.near h ∧ c.rep t ∈ closure half \ e.near h) := fun {c d u} hc hd hu t => by
    by_cases h1 : c.rep t ∈ e.near h
    · exact Or.inl (hu t (Or.inl h1)).symm
    · by_cases h2 : d.rep (u t) ∈ e.near h
      · exact Or.inl (hu t (Or.inr h2)).symm
      · exact Or.inr ⟨⟨hd (mem _ _), h2⟩, hc (mem _ _), h1⟩
  obtain ⟨E', cE', qE', lE', dE'⟩ := swap (γ := γ) (γ' := γ') c1 c2 (C := closure half \ e.near h)
    (isClosed_closure.sdiff (IGBlueprint.Lib.N10_9Fin.isOpen_near e h))
    (fun x => by
      rcases x with t | t
      · exact alt hS.1.2.2 hS'.1.2.2 m1 t
      · exact alt hS.2.1.2.2 hS'.2.1.2.2 m2 t)
    (fun x y he => by
      rcases x with s | s <;> rcases y with t | t
      · exact congrArg _ (congrArg _ (inj hS.2.2.1 he))
      · exact cross s t he
      · exact (cross t s he.symm).symm
      · exact congrArg _ (congrArg _ (inj hS.2.2.2.1 he)))
    (a := q) (b := l) (by rw [r2]; exact qS) (by rw [r2]; exact off hS) (N11_4Rba.near_conn e h) cE
    (disjoint_left.2 fun z h1 h2 => h2.2 h1) (dE.mono_right r1) hZ lZ qE lE
  rw [r2] at dE'
  exact lh (subset_closure (reg_half hS (sub_reg hS cE' dE' qE' hq lE')))

/-- **The region between the shields near an end.** -/
theorem reg_same (hS : usable S) (hS' : usable S') {e : End} {h : ℝ}
    (hm : ∀ t : Side, OrderedMatch (e.near h) (t.select S.1 S.2) (t.select S'.1 S'.2)) : reg S ∩ e.near h = reg S' ∩ e.near h :=
  Subset.antisymm (fun _ hq => ⟨reg_sub hS hS' hm hq.1 hq.2, hq.2⟩)
    fun _ hq => ⟨reg_sub hS' hS (fun t => match_symm (hm t)) hq.1 hq.2, hq.2⟩

variable {k : ℝ} {p : Profile} {J₀ J₁ : Junction} {D₀ D₁ : ℝ} {w : Walks} {d : ChordData} {u : Curve}

/-- **An admissible chord after a path between the shields.** -/
theorem site_of (hS : usable (shields w)) (hb : J₀.e = .bottom) (ht : J₁.e = .top) (ok : OkAtA k p J₀ J₁ D₀ D₁ w d u) (hp : PathIn J₀ D₀ w u) :
    Site (flanks w) (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace d (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).finish (rdW k p) ∧
    d.region = reg (shields w) \ (zoomEnd J₀.e (-(h₀ J₀ D₀)) u).trace := by
  obtain ⟨y, hy, eP, eT⟩ := hp
  have fs := strip_of hS
  set f := betweenChart (shields w).1 (shields w).2 with hf
  set P := zoomEnd J₀.e (-(h₀ J₀ D₀)) u with hP
  have fc : ContinuousOn f (closure half) := fs.1.1.2
  have fi : InjOn f (closure half) := fs.2
  have f0 : f (pt 0) = pt 0 := fs.1.2.1
  have yc : ∀ r ∈ Icc (0 : ℝ) 1, y.run r ∈ closure half := fun r hr => by
    rcases hr.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact (show y.run 0 = pt 0 from hy.start) ▸ (zero_real ▸ real_cl 0)
    · exact subset_closure (hy.sub ⟨r, ⟨h1, hr.2⟩, rfl⟩)
  have ytr : y.trace ⊆ closure half := by rintro _ ⟨r, hr, rfl⟩; exact yc r hr
  have Pin : ∀ q ∈ P.trace, q = pt 0 ∨ q ∈ reg (shields w) := fun q hq => by
    rw [eP] at hq
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hq
    rcases hr.1.eq_or_lt with h1 | h1
    · left; rw [← h1, show y.run 0 = pt 0 from hy.start, f0]
    · exact Or.inr ⟨_, hy.sub ⟨r, ⟨h1, hr.2⟩, rfl⟩, rfl⟩
  have tr : P.finish ∈ reg (shields w) := by
    rw [eT]; exact ⟨_, hy.sub ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩, rfl⟩
  have pr : ∀ q, q ∈ pair (shields w) ↔ q ∈ ⋃ s, (flanks w s).trace := fun q => by
    rw [mem_iUnion]
    constructor
    · rintro (h1 | h1)
      exacts [⟨.left, h1⟩, ⟨.right, h1⟩]
    · rintro ⟨s, h1⟩
      cases s
      exacts [Or.inl h1, Or.inr h1]
  have site : Site (flanks w) P.trace d P.finish (rdW k p) := by
    refine ⟨ok.good, fun s => (shield_of hS s).1, fun s => (shield_of hS s).2, ?_, ok.region, (N4_1.isCompact_trace _).isClosed, ?_, ?_, ?_, ok.tip,
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_, ?_, ?_, ?_, ok.off_path, ok.off_flanks⟩
    · intro s t hst q h1 h2
      cases s <;> cases t
      · exact absurd rfl hst
      · exact shields_meet hS h1 h2
      · exact shields_meet hS h2 h1
      · exact absurd rfl hst
    · exact isPreconnected_Icc.image _ (run_on _)
    · exact fun q hq => (Pin q hq).imp id fun h1 => reg_half hS h1
    · exact fun s q hq h1 => (Pin q hq).resolve_right fun h2 => disjoint_left.1 (reg_off hS) h2 ((pr q).2 (mem_iUnion.2 ⟨s, h1⟩))
    · exact fun h1 => zero_off (h1 ▸ reg_half hS tr)
    · have : P.trace \ {P.finish} = f '' (y.run '' Ico 0 1) := by
        rw [eP, eT]
        ext q
        constructor
        · rintro ⟨⟨_, ⟨r, hr, rfl⟩, rfl⟩, hn⟩
          exact ⟨_, ⟨r, ⟨hr.1, hr.2.lt_of_ne fun h1 => hn (by rw [h1]; rfl)⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
          have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.le⟩
          refine ⟨⟨_, ⟨r, hr', rfl⟩, rfl⟩, fun h1 => hr.2.ne ?_⟩
          exact hy.simple hr' ⟨zero_le_one, le_rfl⟩ (fi (yc r hr') (yc 1 ⟨zero_le_one, le_rfl⟩) h1)
      rw [this]
      exact (isPreconnected_Ico.image _ ((run_on y).mono Ico_subset_Icc_self)).image _
        (fc.mono (by rintro _ ⟨r, hr, rfl⟩; exact yc r ⟨hr.1, hr.2.le⟩))
    · have := ok.goal
      rw [ht] at this
      exact this.trans IGBlueprint.Lib.N7_1C.exchange_zero
    · intro s
      have := ok.banks s
      rw [hb] at this
      exact this
  refine ⟨site, ?_⟩
  -- the region
  have cR : IsPreconnected (reg (shields w) \ P.trace) := by
    obtain ⟨q, -, e'⟩ := IGBlueprint.R11w.Crl.between_region (a := 0) (b := 0) hS
    have := (IGBlueprint.R11w.Rdm.region_minus fc fi hy eP (X := reg (shields w))
      ⟨P.finish, tr, ((fs.1.1.1.2.1.2.isPreconnected).connectedComponentIn tr).symm⟩).1
    show IsPreconnected (f '' half \ P.trace)
    rw [← this]
    exact (N11_4Pok.diff_conn hy).image _ (fc.mono (sdiff_subset.trans subset_closure))
  obtain ⟨z, hz, ez⟩ := site.comp
  have hdR : IsPreconnected d.region := by rw [ez]; exact isPreconnected_connectedComponentIn
  -- a point of the region between the shields, near the tip
  obtain ⟨q, hq, hqr⟩ : ∃ q ∈ d.region, q ∈ reg (shields w) := by
    have h0 : (pt 0 : Sph) ∈ closure half := zero_real ▸ real_cl 0
    have h1 : Tendsto d.f (𝓝[half] (pt 0)) (𝓝 (d.f (pt 0))) := (ok.good.2.1.2 _ h0).tendsto.mono_left (nhdsWithin_mono _ subset_closure)
    have h2 : reg (shields w) ∈ 𝓝 (d.f (pt 0)) := by
      rw [show d.f (pt 0) = P.finish from site.launch]
      exact fs.1.1.1.2.1.1.mem_nhds tr
    have : (𝓝[half] (pt 0 : Sph)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
    obtain ⟨x, h3, h4⟩ := ((h1.eventually_mem h2).and self_mem_nhdsWithin).exists
    exact ⟨d.f x, ⟨x, h4, rfl⟩, h3⟩
  refine Subset.antisymm (fun v hv => ⟨?_, fun h1 => site.region_off hv (Or.inr h1)⟩) ?_
  · exact sub_reg hS hdR (disjoint_left.2 fun x hx h1 => site.region_off hx (Or.inl ((pr x).1 h1))) hq hqr hv
  · have h1 : reg (shields w) \ P.trace ⊆ connectedComponentIn (half \ ((⋃ s, (flanks w s).trace) ∪ P.trace)) q :=
      cR.subset_connectedComponentIn ⟨hqr, fun h1 => site.region_off hq (Or.inr h1)⟩ fun x hx => ⟨reg_half hS hx.1, by
        rintro (h2 | h2)
        · exact disjoint_left.1 (reg_off hS) hx.1 ((pr x).2 h2)
        · exact hx.2 h2⟩
    rw [ez] at hq ⊢
    rwa [connectedComponentIn_eq hq]

end IGBlueprint.Lib.N11_4Rtw
