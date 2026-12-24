import IGBlueprint.Lib.N11_4SqmPth
import IGBlueprint.Lib.N11_4SdmSta

/-! # Node 11.4, the middle of a walk: `SetStepB` from the parts of `N11_4SqmDefs`

`setStepB_of`: **`SetStepB`** from `NestStep`, `ReadXStep`, `ReadYStep`, `LineStep`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N11_4Sqm

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_4Sdm IGBlueprint.Lib.N11_4Ssa
open IGBlueprint.Lib.N11_4Scw (Rdy)
open IGBlueprint.Lib.N11_4Sqg (Pair Lies Arc Setup Ini up Order Known SetStepB)
open IGBlueprint.Lib.N12_2Fin (tip tip_near near_iff level_iff level_near)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt} {c a : Curve} {e : End} {N C : Set Sph} {K₁ K₂ : Set Curve} {σ τ : ℝ}

theorem mem_up {S : Set Sph} {p : Sph} : p ∈ up Φ e '' S ↔ zm e (Φ.h e) p ∈ S := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    show zm e _ (dilation _ q) ∈ S
    rw [zm_dil]; exact hq
  · intro h
    exact ⟨_, h, zm_inj e (Φ.h e) (zm_dil e _ _)⟩

theorem zm_half {p : Sph} (e : End) (h : ℝ) (hp : p ∈ closure half) : zm e h p ∈ closure half := N6_5.dilation_mapsTo_closure_half (Real.exp_pos _) hp

theorem Slab.tr (S : Slab N C c a σ τ) : a.trace = c.run '' Icc σ τ := by
  rw [S.eq]; exact N15_1.trace_part c S.pos.le S.lt.le S.hi.le

theorem Slab.arc (S : Slab N C c a σ τ) (hc : c.Simple) (hh : c.trace ⊆ closure half) : Arc N C a := by
  have cr := N11_3Fin.run_cont c
  have h1 : σ ∈ I := ⟨S.pos.le, S.lt.le.trans S.hi.le⟩
  have h2 : τ ∈ I := ⟨S.pos.le.trans S.lt.le, S.hi.le⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [S.eq]; exact simple_part hc cr h1 h2 S.lt
  · rw [S.tr]; rintro _ ⟨r, hr, rfl⟩; exact hh ⟨r, mem_I h1 h2 hr, rfl⟩
  · rw [S.eq]; exact (seg_ends cr h1 h2).1 ▸ S.inN σ ⟨S.pos.le, le_rfl⟩
  · rw [S.eq]; exact (seg_ends cr h1 h2).2 ▸ S.inC τ ⟨le_rfl, S.hi.le⟩

/-- A bank is covered by the two sets and its piece. -/
theorem Slab.cov (S : Slab N C c a σ τ) {p : Sph} (hp : p ∈ c.trace) : p ∈ N ∨ p ∈ C ∨ p ∈ a.trace := by
  obtain ⟨r, hr, rfl⟩ := hp
  rcases le_total r σ with h | h
  · exact Or.inl (S.inN r ⟨hr.1, h⟩)
  rcases le_total τ r with h' | h'
  · exact Or.inr (Or.inl (S.inC r ⟨h', hr.2⟩))
  · exact Or.inr (Or.inr (S.tr ▸ ⟨r, ⟨h, h'⟩, rfl⟩))

/-- The strokes lie in the closed half plane. -/
theorem stroke_half (h : Ready Φ N₀ B₀ z) {ς : Curve} (S : Stroke Φ z ς) : ς.trace ⊆ closure half := by
  obtain ⟨φ, V, Ln, -, hV⟩ := h.lane
  have h1 : ς.openTrace ⊆ closure half := S.inside.trans (union_subset ((hV.trans Ln.sub).trans subset_closure) (by rw [N11_4Ssn.wal_eq z.x]; exact Ln.chord.2.2))
  have h2 : ς.run '' closure (Ioo 0 1) ⊆ closure (ς.run '' Ioo 0 1) := image_closure_subset_closure_image (N17_2Window.continuous_run ς)
  rw [closure_Ioo zero_ne_one] at h2
  exact h2.trans (closure_minimal h1 isClosed_closure)

/-- What lies off the core of the far end lies in the far set. -/
theorem far_mem (E : At Φ N C K₁ K₂) {p : Sph} (hp : p ∈ closure half) (h : p ∉ Φ.b.near (Φ.h Φ.b - 6 * Φ.L)) : zm Φ.b (Φ.h Φ.b) p ∈ C := by
  refine E.nest.low _ (zm_half _ _ hp) fun h1 => h ?_
  rw [E.based.at_, E.based.len] at h1
  rw [sub_eq_add_neg]; exact (zoom_mem_near _ _ _ _).1 h1

/-- **At a boxed end the arc of the walk lies in the far set.** -/
theorem arc_mem (E : At Φ N C K₁ K₂) (hb : Boxed Φ.i Φ.b Φ.u) {y : Curve} (M : Φ.Mid y c) {p : Sph} (hp : p ∈ (Φ.arc c).trace) (hh : p ∈ closure half) :
    zm Φ.b (Φ.h Φ.b) p ∈ C := by
  have L0 := E.geo.pos
  obtain ⟨⟨t, ht, h1, h2, h3⟩, -⟩ := M.boxed₁ hb
  set r := zoomEnd Φ.b (Φ.h Φ.b) (Φ.arc c).rev with hr
  have rr := N11_3Fin.run_cont r
  have hpr : zm Φ.b (Φ.h Φ.b) p ∈ r.trace := by
    have : r.trace = zm Φ.b (Φ.h Φ.b) '' (Φ.arc c).rev.trace := N62_6Fin.trace_map' (zm_cont Φ.b (Φ.h Φ.b)).continuousOn
    rw [this, N14_1.trace_rev_eq]; exact mem_image_of_mem _ hp
  obtain ⟨u, hu, e⟩ := hpr
  rcases le_total u t with h | h
  · refine E.nest.box hb (r.part 0 t) h1 ?_ ?_
    · rw [E.based.at_, E.based.len]
      rw [show (r.part 0 t).finish = r.run t from (seg_ends rr I0 ht).2]; exact h2
    · rw [N15_1.trace_part r le_rfl ht.1 ht.2, ← e]; exact ⟨u, ⟨hu.1, h⟩, rfl⟩
  · refine E.nest.low _ (zm_half _ _ hh) ?_
    rw [E.based.at_, E.based.len, ← e]
    exact fun k => h3 u ⟨h, hu.2⟩ (N10_9Fin.near_mono (by linarith) k)

theorem strokes_mem (E : At Φ N C K₁ K₂) (h : Ready Φ N₀ B₀ z) {ς : Curve} (S : Stroke Φ z ς) {p : Sph} (hp : p ∈ ς.trace) : zm Φ.b (Φ.h Φ.b) p ∈ C := by
  have L0 := E.geo.pos
  have hh := stroke_half h S hp
  rcases S.stop with ⟨hb, -, M, e⟩ | ⟨-, -, -, h1⟩
  · have hi : z.μ ≠ .idle := fun hz => (h.idle hz).2.1 hb
    refine arc_mem E hb M ?_ hh
    rw [e, N7_3Fin.trace_join (join_ok h hi S)]; exact Or.inr hp
  · refine far_mem E hh fun k => disjoint_left.1 h1 hp (N10_9Fin.near_mono ?_ k)
    split_ifs <;> linarith

/-- **The sets and the pieces at one state.** -/
theorem site_core (E : At Φ N C K₁ K₂) (B₀' : Based Φ.p Φ.L A Φ.a Φ.J₀) (hz : Rdy Φ N₀ B₀ z)
    (X : ReadX Φ N C K₁ z.x) (Y : ReadY Φ N C K₂ z.y (flk Φ z.x z.y Φ.s) c) (ln : LineStep) :
    N11_4Sqg.Site Φ (6 * Φ.L) z 2 N C (rdX Φ.J₁ (nk Φ z.x)) c := by
  have h := hz.1
  have L0 := E.geo.pos
  set a := rdX Φ.J₁ (nk Φ z.x) with ha
  obtain ⟨σ, τ, S⟩ := X.slab
  obtain ⟨σ', τ', S', hn⟩ := Y.slab
  obtain ⟨φ, V, Ln, hw, hV⟩ := h.lane
  have eb : gEnd Φ 2 = Φ.b := rfl
  set η := flk Φ z.x z.y Φ.s with hη
  have hwal : wal Φ z.y = η.trace := N11_4Ssn.wal_eq z.x z.y
  have xh : z.x.trace ⊆ closure half := Ln.mid.1.2.2
  have ηh : η.trace ⊆ closure half := Ln.chord.2.2
  have half' : ∀ {c : Curve}, c.trace ⊆ closure half → (hat Φ c).trace ⊆ closure half := fun {c} hc => by
    rw [hat_trace]; rintro _ ⟨q, hq, rfl⟩; exact zm_half _ _ (hc hq)
  have xs := hat_simple Φ Ln.mid.2.1 xh
  have ηs := hat_simple Φ Ln.simple ηh
  have P := posed E.geo B₀' h
  have Ph : z.P.trace ⊆ closure half := by
    obtain ⟨p1, -⟩ := N11_4Ssn.thr h.way.simple (way_trace h (launch_mem h)) (launch_ne E.geo h)
    exact (N11_4Ssn.pre_trace h.way.simple p1).trans (way_half h)
  have PC : ∀ p ∈ z.P.trace, zm Φ.b (Φ.h Φ.b) p ∈ C := fun p hp => by
    refine E.nest.low _ (zm_half _ _ (Ph hp)) ?_
    rw [E.based.at_, E.based.len]; exact path_far E.geo B₀' h Y.stays hp
  have meet : a.trace ∩ c.trace ⊆ C := by
    obtain ⟨c₁, k₁, e₁⟩ := X.ini
    obtain ⟨c₂, k₂, e₂⟩ := Y.ini
    exact (inter_subset_inter (N11_4Ssn.pre_trace (E.nest.setup.mem₁ _ k₁).1 e₁) (N11_4Ssn.pre_trace (E.nest.setup.mem₂ _ k₂).1 e₂)).trans (E.nest.setup.meet _ k₁ _ k₂)
  have arc₁ := S.arc xs (half' xh)
  have arc₂ := S'.arc ηs (half' ηh)
  have sa : a.trace ⊆ (hat Φ z.x).trace := by
    rw [S.tr]; exact image_mono (Icc_subset_Icc S.pos.le S.hi.le)
  have sc : c.trace ⊆ (hat Φ η).trace := by
    rw [S'.tr]; exact image_mono (Icc_subset_Icc S'.pos.le S'.hi.le)
  have mx : ∀ {c : Curve} {p : Sph}, zm Φ.b (Φ.h Φ.b) p ∈ (hat Φ c).trace ↔ p ∈ c.trace := fun {c p} => by
    rw [hat_trace]; exact (zm_inj _ _).mem_set_image
  have launch : zm Φ.b (Φ.h Φ.b) z.d.launch ∈ C := PC _ (P.tip ▸ ⟨1, I1, rfl⟩)
  have wide : ∀ p ∈ closure half, p ∉ Φ.b.near (Φ.h Φ.b - 6 * Φ.L) → zm Φ.b (Φ.h Φ.b) p ∈ C := fun p hp k => far_mem E hp k
  have off : ∀ q, zm Φ.b (Φ.h Φ.b) q ∈ (a.trace ∪ c.trace) \ (N ∪ C) → q ∈ Φ.b.near (Φ.h Φ.b - 6 * Φ.L) := fun q hq => by
    by_contra k
    have qh : q ∈ closure half := by
      rcases hq.1 with h1 | h1
      · exact xh (mx.1 (sa h1))
      · exact ηh (mx.1 (sc h1))
    exact hq.2 (Or.inr (wide q qh k))
  refine
    { pair := E.nest.setup.pair
      arc₁ := arc₁
      arc₂ := arc₂
      meet := meet
      rail₁ := ?_
      rail₂ := ?_
      cover := ?_
      launch := mem_up.2 launch
      goal := ?_
      marks := ?_
      strokes := ?_
      near := ?_
      wide := fun p hp k => mem_up.2 (wide p hp k)
      recs := ?_
      order := ?_ }
  · intro q hq
    have hq := mem_up.1 hq
    have h1 : q ∈ z.x.trace := mx.1 (sa hq.1)
    show q ∈ z.x.openTrace
    have hx := Ln.mid.1
    have t0 : ∀ e : End, q ≠ tip e := by
      have k0 : zm Φ.b (Φ.h Φ.b) (tip Φ.b) ∈ N := by
        rw [zm_tip]
        have h0 := S.inN 0 ⟨le_rfl, S.pos.le⟩
        have h2 : (hat Φ z.x).run 0 = tip Φ.b := by
          have h3 : (hat Φ z.x).start = zm Φ.b (Φ.h Φ.b) (Φ.b.outward z.x).start := N62_6Fin.start_map' (zm_cont _ _).continuousOn
          rw [N12_2Fin.out_start hx, zm_tip] at h3; exact h3
        rwa [h2] at h0
      have k1 : zm Φ.b (Φ.h Φ.b) (tip Φ.a) ∈ C := by
        rw [zm_tip]
        have h0 := S.inC 1 ⟨S.hi.le, le_rfl⟩
        have h2 : (hat Φ z.x).run 1 = tip Φ.a := by
          have h3 : (hat Φ z.x).finish = zm Φ.b (Φ.h Φ.b) (Φ.b.outward z.x).finish := N62_6Fin.finish_map' (zm_cont _ _).continuousOn
          rw [show (Φ.b.outward z.x).finish = tip (oth Φ.b) from N12_2Fin.out_finish hx, show oth Φ.b = Φ.a from oth_B _, zm_tip] at h3; exact h3
        rwa [h2] at h0
      intro e hqe
      have : e = Φ.a ∨ e = Φ.b := by
        show e = endA Φ.i ∨ e = endB Φ.i
        cases Φ.i <;> cases e <;> simp [endA, endB]
      rcases this with rfl | rfl
      · exact hq.2 (Or.inr (hqe ▸ k1))
      · exact hq.2 (Or.inl (hqe ▸ k0))
    obtain ⟨t, ht, e⟩ := h1
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun k => t0 .bottom ?_, lt_of_le_of_ne ht.2 fun k => t0 .top ?_⟩, e⟩
    · rw [← e, ← k]; exact hx.1
    · rw [← e, k]; exact hx.2.1
  · intro q hq
    have hq := mem_up.1 hq
    show q ∈ wal Φ z.y \ z.P.trace
    exact ⟨hwal ▸ mx.1 (sc hq.1), fun k => hq.2 (Or.inr (PC q k))⟩
  · rintro p ⟨-, hp⟩
    refine mem_up.2 ?_
    rcases hp with (hp | hp) | hp
    · rw [ite_eq_right (by decide)] at hp
      rcases S.cov (mx.2 hp) with h1 | h1 | h1
      exacts [Or.inl (Or.inl (Or.inl h1)), Or.inl (Or.inl (Or.inr h1)), Or.inl (Or.inr h1)]
    · rw [hwal] at hp
      rcases S'.cov (mx.2 hp) with h1 | h1 | h1
      exacts [Or.inl (Or.inl (Or.inl h1)), Or.inl (Or.inl (Or.inr h1)), Or.inr h1]
    · exact Or.inl (Or.inl (Or.inr (PC p hp)))
  · rw [h.goal, N11_4Sdj.turn_zero, ite_eq_left rfl]
    refine mem_up.2 ?_
    rw [eb, zm_tip]
    refine E.nest.top _ ?_ (by rw [E.based.at_]; exact tip_near _ _)
    have h3 := Ln.mid.1
    have k0 : pt 0 ∈ closure half := h3.1 ▸ xh (show z.x.start ∈ _ from ⟨0, I0, rfl⟩)
    have k1 : pole ∈ closure half := h3.2.1 ▸ xh (show z.x.finish ∈ _ from ⟨1, I1, rfl⟩)
    cases Φ.b
    exacts [k0, k1]
  · intro v hv hq
    have hq := mem_up.1 hq
    by_cases v0 : v = 0
    · subst v0
      rw [show z.d.f (realPt 0) = z.d.launch by rw [N7_3Fin.realPt_zero]; rfl] at hq
      exact hq.2 (Or.inr launch)
    · refine (h.clean v hv v0).2 (N10_9Fin.near_mono ?_ (off _ hq))
      split_ifs <;> linarith
  · rintro ς (S1 | rfl) p hp
    · exact mem_up.2 (strokes_mem E h S1 hp)
    · rw [N7_3Base.curve_trace_const, mem_singleton_iff] at hp
      exact hp ▸ mem_up.2 launch
  · intro p hp hn
    rw [mem_up] at hn
    rw [eb] at hn ⊢
    have h1 : p ∈ Φ.b.near (Φ.h Φ.b - 6 * Φ.L) := by by_contra k; exact hn (Or.inr (wide p hp k))
    have h2 : p ∉ Φ.b.near (Φ.h Φ.b + 11 / 2 * Φ.L) := fun k => hn (Or.inl (E.nest.top _ (zm_half _ _ hp) (by
      rw [E.based.at_, E.based.len]; exact (zoom_mem_near _ _ _ _).2 k)))
    refine ⟨?_, N10_9Fin.near_mono (by linarith) h1⟩
    rcases near_iff.1 h1 with h3 | ⟨h3, h4, h5⟩
    · exact absurd (h3 ▸ tip_near _ _) h2
    · have h6 : ¬Φ.h Φ.b + 11 / 2 * Φ.L < Φ.b.sign * level p := fun k => h2 (near_iff.2 (Or.inr ⟨h3, h4, k⟩))
      rw [abs_le]
      revert h5 h6
      cases Φ.b <;> simp only [End.sign] <;> intro h5 h6 <;> constructor <;> linarith
  · intro _ q hq
    have hq := mem_up.1 hq
    have cross : ∀ {r : Prop}, zm Φ.b (Φ.h Φ.b) q ∈ a.trace → zm Φ.b (Φ.h Φ.b) q ∈ c.trace → r := fun h1 h2 => absurd (Or.inr (meet ⟨h1, h2⟩)) hq.2
    have ina : q ∈ z.x.trace → zm Φ.b (Φ.h Φ.b) q ∈ a.trace := fun k => by
      rcases S.cov (mx.2 k) with h1 | h1 | h1
      exacts [absurd (Or.inl h1) hq.2, absurd (Or.inr h1) hq.2, h1]
    have inc : q ∈ wal Φ z.y → zm Φ.b (Φ.h Φ.b) q ∈ c.trace := fun k => by
      rcases S'.cov (mx.2 (hwal ▸ k)) with h1 | h1 | h1
      exacts [absurd (Or.inl h1) hq.2, absurd (Or.inr h1) hq.2, h1]
    refine ⟨fun k => X.seen (mem_up.2 (ina k)), fun k => absurd (Or.inr (PC q k)) hq.2, fun k => Or.inl ?_⟩
    exact Y.seen (mem_up.2 ⟨inc k, fun k => hq.2 (Or.inl k)⟩)
  · refine ln Φ N₀ B₀ z N C a c σ τ σ' τ' hz E.nest.setup.pair S S' (fun p hp => mem_up.2 (PC p hp)) fun r hr hp => ?_
    refine path_off E.geo B₀' h Y.stays S'.hi.le hn hp r hr ?_
    exact (zm_dil _ _ _).symm

/-- **`SetStepB` from its parts.** -/
theorem setStepB_of {Adm : Profile → ℝ → Scheme → Prop} (hv : ∀ p L A, Adm p L A → ∀ e, (A e).valid p e L)
    (h1 : NestStep) (h2 : ReadXStep) (h3 : ReadYStep) (h4 : LineStep)
    (i : Bool) (k : ℝ) (p : Profile) : SetStepB Adm i k p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL A hA J₀ J₁ B₀ B₁ s n₀ b₀
  have wv : J₁.e.wallValue (J₁.p.wall s) = (endB i).wallValue (p.wall s) := by rw [B₁.at_, B₁.prof]
  have act : Twin i (endB i) (p.wall s) ∨ Boxed i (endB i) (p.wall s) → J₁.e.wallValue (J₁.p.wall s) ≠ 0 := by
    rw [wv]
    rintro (h | h)
    · exact h.2.ne'
    · unfold N11_4Sde.Boxed at h; split_ifs at h; exacts [h.ne', h.ne]
  have ex : ¬(Twin i (endB i) (p.wall s) ∧ Boxed i (endB i) (p.wall s)) := by
    rintro ⟨⟨hi, h5⟩, h6⟩
    unfold N11_4Sde.Boxed at h6; rw [hi] at h5 h6
    exact absurd h5 (not_lt.2 (le_of_lt h6))
  obtain ⟨N, C, K₁, K₂, nest⟩ := h1 J₁ s _ _ B₁.ok B₁.mid B₁.edge act ex
  refine ⟨N, C, K₁, K₂, 6 * L, 80 * L, nest.setup, ?_⟩
  intro Cp D D₀ D₁ Φ ok
  refine ⟨fun k => rdX J₁ (k.2.1 s.opp), fun k => rdY J₁ s (Twin i (endB i) (p.wall s)) (Boxed i (endB i) (p.wall s)) (k.2.1 s), ?_, ?_, ?_⟩
  · exact (h2.1 J₁ B₁.ok).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
  · exact (h3.1 J₁ s _ _ B₁.ok fun h => act (Or.inl h)).comp ((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd))
  have G : Geo Φ := N11_4Sdc.geo_of (Φ := Φ) (hv p L A hA) B₀ B₁ le_rfl ok
  have E : At Φ N C K₁ K₂ := ⟨G, B₁, ok, nest⟩
  have ex : ∀ z : Pt, flk Φ z.x z.y s.opp = z.x := fun z => ite_eq_right (by show s.opp ≠ s; cases s <;> decide)
  have eF : ∀ z : Pt, rdX J₁ ((key Φ z).2.1 s.opp) = rdX Φ.J₁ (nk Φ z.x) := fun z => by
    show rdX J₁ (J₁.nearArc _ (flk Φ z.x z.y s.opp)) = _
    rw [ex]; rfl
  refine ⟨fun z hz => ?_, fun z z' hz hz' he => ?_⟩
  · have X := (h2.2 Φ N C K₁ K₂ E).1 z.x hz.1.around.mid
    have Y := (h3.2 Φ N C K₁ K₂ E).1 z.x z.y hz.1.around.first
    show Ini K₁ (rdX J₁ ((key Φ z).2.1 s.opp)) ∧ Ini K₂ (pcY Φ z.x z.y) ∧ N11_4Sqg.Site Φ (6 * L) z 2 N C (rdX J₁ ((key Φ z).2.1 s.opp)) (pcY Φ z.x z.y)
    rw [eF]
    exact ⟨X.ini, Y.ini, site_core E B₀ hz X Y h4⟩
  · have e1 : Φ.C.middle Φ.L Φ.D false z.x = Φ.C.middle Φ.L Φ.D false z'.x := congrArg (fun r => r.1.1.1) he
    have e2 : (Φ.seen z.y).1 = (Φ.seen z'.y).1 := congrArg (fun r => r.1.1.2) he
    refine ⟨?_, (h3.2 Φ N C K₁ K₂ E).2 z.x z'.x z.y z'.y hz.1.around.first hz'.1.around.first e2⟩
    show rdX J₁ ((key Φ z).2.1 s.opp) = rdX J₁ ((key Φ z').2.1 s.opp)
    rw [eF, eF]
    exact (h2.2 Φ N C K₁ K₂ E).2 z.x hz.1.around.mid z'.x hz'.1.around.mid e1

end IGBlueprint.Lib.N11_4Sqm
