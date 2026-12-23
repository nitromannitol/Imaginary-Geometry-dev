import IGBlueprint.Lib.N46_3FinPrj
import IGBlueprint.Lib.N46_3FinOne
import IGBlueprint.Lib.N46_3FinRng
import IGBlueprint.Lib.N46_3FinPck
import IGBlueprint.Lib.N50_2FinZPrp
import IGBlueprint.Lib.N54_2FinLin

/-!
# Node 46.3: the chart of the full strip gives the projection

`Ful a c l`: two lines with one gap and its lens, with the ends at the two ends of the strip. `epr l`: a point of the closed half-plane goes to
the exponential of its image in the strip. `Ful.prj`: this map is a projection as in `Prj`. `once_exp`: a point of the open strip and a point
of the closed strip with the same exponential are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin (Str)
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Adm Diam pk pk_mem pk_injective continuous_pk unpack_pk pk_re Below)
open IGBlueprint.Lib.N29_7Fin (LiftOK exists_walls)

structure Ful (a c : Passage) (l : Lens) : Prop where
  str : Str a c
  apart : range a.pos ∩ range c.pos = ∅
  conn : IsConnected (a.gapRegion c)
  inc : l.incident a c

/-- The closed strip. -/
def Cs (a c : Passage) : Set ℂ := {w | w ∉ downSet a.pos ∧ w ∉ upSet c.pos}

variable {a c : Passage} {l : Lens}

/-- **The exponential** identifies no point of the open strip with another point of the closed strip. -/
theorem once_exp (H : Str a c) {u w : ℂ} (hu : u ∈ a.gapRegion c) (hw : w ∈ Cs a c) (e : Complex.exp u = Complex.exp w) : u = w := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have hd : u = deck n w := by rw [hn]; unfold deck fullTurn; push_cast; ring
  rcases lt_trichotomy n 0 with h | h | h
  · -- `u` lies on a lower sheet, below the lower line
    exfalso
    have h1 : deck (-n) u = w := by rw [hd]; unfold deck; push_cast; ring
    have h2 : deck 1 u ∈ upSet (deck 1 ∘ a.pos) := (N50_2Fin.LastZ.deck_side H.la 1 u).1.2 hu.1
    have h3 : ∀ m : ℕ, deck (m + 1) u ∈ upSet c.pos := fun m => by
      induction m with
      | zero => simpa using H.h2.2 h2
      | succ m ih =>
        have h4 := H.h2.2 ((N50_2Fin.LastZ.deck_side H.la 1 _).1.2 (H.h1.2 ih))
        rwa [show deck 1 (deck ((m : ℤ) + 1) u) = deck (((m + 1 : ℕ) : ℤ) + 1) u by unfold deck; push_cast; ring] at h4
    have h5 := h3 (-n - 1).toNat
    rw [show (((-n - 1).toNat : ℕ) : ℤ) + 1 = -n by rw [Int.toNat_of_nonneg (by omega)]; ring, h1] at h5
    exact hw.2 h5
  · rw [hd, h]; unfold deck; simp
  · exfalso
    have h1 : deck (-n) u = w := by rw [hd]; unfold deck; push_cast; ring
    have h2 : ∀ x, x ∈ downSet c.pos → deck (-1) x ∈ downSet a.pos := fun x hx => by
      have h3 := H.h2.1 hx
      have h4 := (N50_2Fin.LastZ.deck_side H.la 1 (deck (-1) x)).2
      rw [show deck 1 (deck (-1) x) = x by unfold deck; push_cast; ring] at h4
      exact h4.1 h3
    have h3 : ∀ m : ℕ, deck (-(m + 1 : ℤ)) u ∈ downSet a.pos := fun m => by
      induction m with
      | zero => simpa using h2 u hu.2
      | succ m ih =>
        have h4 := h2 _ (H.h1.1 ih)
        rwa [show deck (-1) (deck (-((m : ℤ) + 1)) u) = deck (-(((m + 1 : ℕ) : ℤ) + 1)) u by unfold deck; push_cast; ring] at h4
    have h5 := h3 (n - 1).toNat
    rw [show -((((n - 1).toNat : ℕ) : ℤ) + 1) = -n by rw [Int.toNat_of_nonneg (by omega)]; ring, h1] at h5
    exact hw.1 h5

/-- The lifted point and its projection. -/
def lpr (l : Lens) (x : Sph) : ℂ := unpack (l.chart (exchange x))
def epr (l : Lens) (x : Sph) : ℂ := Complex.exp (lpr l x)

theorem exch_Aa {x : Sph} (hx : x ∈ Aa) : ∃ v ∈ closure H \ {0}, exchange x = pt v := by
  have h1 : exchange x ∈ closure half := N17_2Raw.mapsTo_exchange hx.1
  have h2 : exchange x ≠ pole := fun h => hx.2 (.inl (by
    show x = pt 0
    rw [← N3_2.exchange_exchange x, h, ← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]))
  have h3 : exchange x ≠ pt 0 := fun h => hx.2 (.inr (by
    show x = pole
    rw [← N3_2.exchange_exchange x, h, N17_2Ends.exchange_pt_zero]))
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h2
  refine ⟨v, ⟨?_, fun h => h3 (by rw [← hv, mem_singleton_iff.1 h]; rfl)⟩, hv.symm⟩
  rw [← hv] at h1
  have h4 : closure H = (OnePoint.some : ℂ → Sph) ⁻¹' closure half := OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image H
  rw [h4]; exact h1

theorem exch_half {x : Sph} (hx : x ∈ half) : ∃ v ∈ H, exchange x = pt v := by
  obtain ⟨v, hv, e⟩ := N17_2Raw.mapsTo_exchange_half hx
  exact ⟨v, hv, e.symm⟩

namespace Ful

variable (F : Ful a c l)
include F

theorem lift : LiftOK l := (exists_walls F.str.la F.str.lc F.inc.1 F.inc.2.2).1

/-- The chart in packed coordinates. -/
theorem lpr_eq {x : Sph} (hx : x ∈ Aa) : l.chart (exchange x) = packed (lpr l x) ∧ ∃ v ∈ closure H \ {0}, exchange x = pt v ∧ lpr l x = l.liftMap v := by
  obtain ⟨v, hv, e⟩ := exch_Aa hx
  have h1 : lpr l x = l.liftMap v := by unfold lpr; rw [e]; rfl
  exact ⟨by rw [h1, e, F.lift.chart v hv]; rfl, v, hv, e, h1⟩

theorem lpr_cont : ContinuousOn (lpr l) Aa := by
  have h1 : MapsTo (fun x => l.chart (exchange x)) Aa (packed '' univ) := fun x hx => ⟨_, trivial, ((F.lpr_eq hx).1).symm⟩
  have h2 : ContinuousOn (fun x => l.chart (exchange x)) Aa :=
    F.inc.1.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => N17_2Raw.mapsTo_exchange hx.1
  have h3 : IsOpenEmbedding packed := OnePoint.isOpenEmbedding_coe.comp
    (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_pk pk_injective N29_5Fin.isOpenMap_pk)
  rw [h3.continuousOn_iff (f := lpr l)]
  exact h2.congr fun x hx => ((F.lpr_eq hx).1).symm

/-- The image lies in the closed strip. -/
theorem lpr_mem {x : Sph} (hx : x ∈ Aa) : lpr l x ∈ Cs a c := by
  have h1 : l.chart (exchange x) ∈ closure l.room := F.inc.1.2.2.2.1.mapsTo (N17_2Raw.mapsTo_exchange hx.1)
  have h2 : closure l.room ⊆ pt '' Adm a.pos c.pos := by
    refine closure_minimal ?_ ((N42_4Fin.isCompact_adm F.str.la F.str.lc).image OnePoint.continuous_coe).isClosed
    rintro _ ⟨z, hz, rfl⟩
    rw [dom_full F.conn F.inc] at hz
    rw [← packed_adm F.str.la F.str.lc]
    exact .inr (.inr ⟨z, ⟨subset_closure hz.1, subset_closure hz.2⟩, rfl⟩)
  obtain ⟨w, hw, e⟩ := h2 h1
  rw [(F.lpr_eq hx).1] at e
  have e : w = pk (lpr l x) := OnePoint.coe_injective e
  rw [e] at hw
  exact ⟨fun h => hw.2.2 ⟨_, h, rfl⟩, fun h => hw.2.1 ⟨_, h, rfl⟩⟩

theorem lpr_open {x : Sph} (hx : x ∈ half) : lpr l x ∈ a.gapRegion c := by
  obtain ⟨v, hv, e⟩ := exch_half hx
  rw [← dom_full F.conn F.inc, show lpr l x = l.liftMap v by unfold lpr; rw [e]; rfl]
  exact F.lift.maps hv

theorem lpr_inj {x y : Sph} (hx : x ∈ Aa) (hy : y ∈ Aa) (e : lpr l x = lpr l y) : x = y :=
  exch_inj (F.inc.1.2.2.2.1.injOn (N17_2Raw.mapsTo_exchange hx.1) (N17_2Raw.mapsTo_exchange hy.1)
    (by rw [(F.lpr_eq hx).1, (F.lpr_eq hy).1, e]))

/-- The limits of the lift at the two ends. -/
theorem lpr_lim {s : Sph} {b : ℝ} (hs : s ∈ closure half) (e : l.chart (exchange s) = pt b) :
    Tendsto (fun x => squeeze (lpr l x).re) (𝓝[Aa] s) (𝓝 b) := by
  have h1 : Tendsto (fun x => l.chart (exchange x)) (𝓝[Aa] s) (𝓝 (pt b)) := by
    rw [← e]
    exact ((F.inc.1.2.2.1.comp N17_2Rev.continuous_exchange.continuousOn fun x hx => N17_2Raw.mapsTo_exchange hx) s hs).mono_left
      (nhdsWithin_mono _ fun x hx => hx.1)
  have h2 : Tendsto (fun x => pt (pk (lpr l x))) (𝓝[Aa] s) (𝓝 (pt b)) :=
    h1.congr' (eventually_nhdsWithin_of_forall fun x hx => (F.lpr_eq hx).1)
  have h3 : Tendsto (fun x => pk (lpr l x)) (𝓝[Aa] s) (𝓝 (b : ℂ)) := (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 h2
  have h4 := (Complex.continuous_re.tendsto _).comp h3
  simpa [Function.comp_def, pk_re] using h4

theorem re_top : Tendsto (fun x => (lpr l x).re) (𝓝[Aa] pt 0) atTop := by
  have h0 : l.chart (exchange (pt 0)) = pt (1:ℝ) := by
    rw [N17_2Ends.exchange_pt_zero, Complex.ofReal_one]; exact (ends_full F.str F.apart F.inc).2
  have h1 := F.lpr_lim (by simpa [realPt] using N9_8.realPt_mem_closure_half 0) h0
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [h1.eventually_const_lt ((abs_lt.1 (N29_5Fin.abs_squeeze_lt M)).2)] with x hx
  exact (N29_5Fin.strictMono_squeeze.lt_iff_lt.1 hx).le

theorem re_bot : Tendsto (fun x => (lpr l x).re) (𝓝[Aa] pole) atBot := by
  have e : exchange pole = pt 0 := by rw [← N17_2Ends.exchange_pt_zero, N3_2.exchange_exchange]
  have h0 : l.chart (exchange pole) = pt (-1:ℝ) := by
    rw [e, Complex.ofReal_neg, Complex.ofReal_one]; exact (ends_full F.str F.apart F.inc).1
  have h1 := F.lpr_lim N1_1.pole_mem_closure_half h0
  refine tendsto_atBot.2 fun M => ?_
  filter_upwards [h1.eventually_lt_const ((abs_lt.1 (N29_5Fin.abs_squeeze_lt M)).1)] with x hx
  exact (N29_5Fin.strictMono_squeeze.lt_iff_lt.1 hx).le

/-- **The projection.** -/
theorem prj : Prj (epr l) where
  cont := Complex.continuous_exp.comp_continuousOn F.lpr_cont
  ne x _ := Complex.exp_ne_zero _
  big := by
    have h1 : Tendsto (fun x => epr l x) (𝓝[Aa] pt 0) (cocompact ℂ) := by
      refine tendsto_norm_atTop_iff_cobounded.1 ?_ |>.mono_right Metric.cobounded_eq_cocompact.le
      refine (Real.tendsto_exp_atTop.comp F.re_top).congr fun x => ?_
      exact (Complex.norm_exp _).symm
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty] at h1
    exact tendsto_comap_iff.1 h1
  small := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_atBot.comp F.re_bot).congr fun x => ?_)
    exact (Complex.norm_exp _).symm
  one x hx y hy e := F.lpr_inj (half_Aa hx) hy (once_exp F.str (F.lpr_open hx) (F.lpr_mem hy) e)
  opn O hO ho := by
    have hV : IsOpen (pt ⁻¹' (exchange '' O)) := by
      rw [im_exch]; exact (ho.preimage N17_2Rev.continuous_exchange).preimage OnePoint.continuous_coe
    have hVH : pt ⁻¹' (exchange '' O) ⊆ H := by
      rintro v ⟨x, hx, e⟩
      obtain ⟨u, hu, e'⟩ := exch_half (hO hx)
      rw [e'] at e; exact OnePoint.coe_injective e ▸ hu
    have himg : epr l '' O = (fun v => Complex.exp (l.liftMap v)) '' (pt ⁻¹' (exchange '' O)) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, hu, e'⟩ := exch_half (hO hx)
        refine ⟨u, ⟨x, hx, e'⟩, ?_⟩
        show Complex.exp (unpack (l.chart (pt u))) = _
        rw [← e']; rfl
      · rintro ⟨v, ⟨x, hx, e⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        show Complex.exp (unpack (l.chart (exchange x))) = _
        rw [e]; rfl
    rw [himg]
    have hd : DifferentiableOn ℂ (fun v => Complex.exp (l.liftMap v)) H := F.lift.diff.cexp
    have hi : InjOn (fun v => Complex.exp (l.liftMap v)) H := fun u hu v hv e => by
      have h1 : ∀ v ∈ H, l.liftMap v ∈ a.gapRegion c := fun v hv => dom_full F.conn F.inc ▸ F.lift.maps hv
      have h2 : l.liftMap v ∈ Cs a c := ⟨fun h => disjoint_left.1 (N29_5Fin.disj F.str.la) (h1 v hv).1 h, fun h => disjoint_left.1 (N29_5Fin.disj F.str.lc) h (h1 v hv).2⟩
      have hz : ∀ v ∈ H, v ∈ closure H \ {0} := fun v hv => ⟨subset_closure hv, fun h => by
        have h3 : (0:ℝ) < v.im := hv
        rw [mem_singleton_iff.1 h] at h3; simp at h3⟩
      exact F.lift.inj (hz u hu) (hz v hv) (once_exp F.str (h1 u hu) h2 e)
    exact N24_3Fin.isOpen_image hV (hd.mono hVH) (hi.mono hVH)

end Ful

end IGBlueprint.Lib.N46_3Fin
