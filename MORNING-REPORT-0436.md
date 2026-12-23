# VP browser mill: morning state (2026-12-17T04:34:48-06:00)

## 1. What was loaded
- 348 obligations in 27 components, loaded in 4 append-only loads:
  - 2026-12-16T21:43:51-06:00: +93 (total 93), tasks sha256 c5bcddbc5eab0c80, components S-BUF-BYTES, S-HTTP-BODY, S-HTTP-HEADERS, S-PARSE-COMB, S-PARSE-URL, S-STR-UTF8
  - 2026-12-16T22:06:53-06:00: +81 (total 174), tasks sha256 3591280dddddef2f, components L-B10-CONTROLS, L-B10-TEXTAREA, L-SELECT-CLIP, S-HTTP-CONN, S-HTTP-REDIRECT, S-STATE-COOKIE
  - 2026-12-16T22:12:42-06:00: +130 (total 304), tasks sha256 bde353e336bcd6c6, components L-BIDI-REORDER, L-CSS-CASCADE, L-CSS-INLINEBLOCK, L-FOCUS-BACK, L-HTML-TREE, L-SCROLL-VIEW, L-UAX14-WRAP, S-CACHE-LRU, S-PARSE-MIME, S-STR-UTIL, S-TLS-STATE
  - 2026-12-16T22:19:53-06:00: +44 (total 348), tasks sha256 f412e2eb4e57f15f, components L-BIDI-RESOLVE, L-CSS-SELECTOR-PARSE, L-UAX14-CLASSES, S-TLS-RECORD
- Every obligation: self-contained Lean 4 core definitions + one fixed theorem statement; elaborates with exactly one `sorry`; component #guard tests pass (build_targets.py --validate, 0 failures at each load).

## 2. Fraction of the defined whole
- Defined whole (targets/SCOPE.json): 31 in-scope components of remaining browser scope (+1 recorded outside it).
- Loaded: 27 of 31 components = 87.1% by component. Not loaded: L-NET-NAV (not loaded: integration code across modules; not a standalone core-only obligation); I-WIRE (not mill-loadable: program construction and pixel testing, not proof; a builder rung's work); S-NET-SOCKET (not mill-loadable: C/FFI trust boundary (register 1224: tiny C shim); not Lean); F-LOWSTAR-NET (not mill-loadable: the mill generates and checks Lean only)
- Proved (kernel-checked by the mill) of loaded obligations: 95 / 348 = 27.3%.
- No obligation count is estimated for unloaded components, so no single obligation-level fraction of the whole is claimed.

| component | loaded | proved | final checks |
|---|---|---|---|
| S-STR-UTF8 | 16 | 5 | 74 |
| S-BUF-BYTES | 16 | 7 | 63 |
| S-PARSE-COMB | 18 | 0 | 90 |
| S-PARSE-URL | 15 | 4 | 63 |
| S-HTTP-HEADERS | 14 | 9 | 42 |
| S-HTTP-BODY | 14 | 3 | 63 |
| S-HTTP-CONN | 14 | 3 | 58 |
| S-HTTP-REDIRECT | 10 | 3 | 39 |
| S-STATE-COOKIE | 16 | 8 | 56 |
| L-B10-CONTROLS | 13 | 4 | 58 |
| L-B10-TEXTAREA | 15 | 2 | 69 |
| L-SELECT-CLIP | 13 | 6 | 44 |
| L-UAX14-WRAP | 13 | 3 | 55 |
| L-CSS-CASCADE | 13 | 6 | 45 |
| L-HTML-TREE | 10 | 2 | 45 |
| S-TLS-STATE | 14 | 7 | 49 |
| L-SCROLL-VIEW | 12 | 2 | 58 |
| L-FOCUS-BACK | 11 | 6 | 35 |
| L-BIDI-REORDER | 11 | 1 | 54 |
| S-STR-UTIL | 17 | 3 | 76 |
| S-PARSE-MIME | 8 | 1 | 37 |
| L-CSS-INLINEBLOCK | 11 | 1 | 51 |
| S-CACHE-LRU | 10 | 1 | 38 |
| S-TLS-RECORD | 12 | 1 | 45 |
| L-CSS-SELECTOR-PARSE | 9 | 0 | 36 |
| L-BIDI-RESOLVE | 13 | 1 | 50 |
| L-UAX14-CLASSES | 10 | 6 | 25 |

## 3. What the mill produced overnight
- Candidates generated: {'f2-r2': 1406, 'base': 12} (total 1418); jobs submitted 146; GPU faults retried 21; generation infra failures 0.
- Driver starts: 2026-12-16T21:54:57-06:00 pid 216862, 2026-12-16T22:01:43-06:00 pid 231262, 2026-12-16T22:14:53-06:00 pid 280786; last event 2026-12-17T04:34:29-06:00 (submit).
- Proved obligations (95):
  - VP.Utf8::encode1_ascii — f2-r2 a1 variant n on Abraham at 2026-12-16T22:02:06-06:00
  - VP.Utf8::encode_nil — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T22:02:06-06:00
  - VP.Utf8::encode_cons — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T22:02:19-06:00
  - VP.Utf8::decode_nil — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T22:06:18-06:00
  - VP.Buf::getU16_putU16 — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T22:17:01-06:00
  - VP.Buf::slice_append_right — f2-r2 a1 variant n on Abraham at 2026-12-16T22:17:39-06:00
  - VP.Url::joinPath_ne_nil — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T22:25:25-06:00
  - VP.Url::resolve_host — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T22:27:49-06:00
  - VP.Headers::lower_length — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T22:28:27-06:00
  - VP.Headers::get_remove — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T22:31:31-06:00
  - VP.Headers::get_case — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T22:31:31-06:00
  - VP.Headers::set_set — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T22:31:42-06:00
  - VP.Headers::parseLine_line — f2-r2 a1 variant n on Abraham at 2026-12-16T22:32:13-06:00
  - VP.Conn::run_append — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T22:35:35-06:00
  - VP.Conn::peerClose_closes — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T22:35:46-06:00
  - VP.Conn::exact_body_done — f2-r2 a1 variant n on Abraham at 2026-12-16T22:41:05-06:00
  - VP.Redirect::nextMethod_head — f2-r2 a1 variant n on Abraham at 2026-12-16T22:41:28-06:00
  - VP.Redirect::nextMethod_307 — f2-r2 a1 variant n on Abraham at 2026-12-16T22:43:09-06:00
  - VP.Cookie::domainMatch_refl — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T22:48:50-06:00
  - VP.Cookie::store_idem — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T22:52:29-06:00
  - VP.FormCtl::toggle_length — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T22:53:08-06:00
  - VP.TextArea::ins_length — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T22:57:24-06:00
  - VP.Select::lo_le_hi — f2-r2 a1 variant n on Abraham at 2026-12-16T23:02:16-06:00
  - VP.Select::collapsed_selected — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:02:24-06:00
  - VP.Select::paste_collapsed — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T23:04:56-06:00
  - VP.Select::paste_selectAll — f2-r2 a1 variant n on Abraham at 2026-12-16T23:05:08-06:00
  - VP.Wrap::width_append — f2-r2 a1 variant n on Abraham at 2026-12-16T23:05:26-06:00
  - VP.Wrap::width_reverse — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:05:26-06:00
  - VP.Cascade::matchCompound_append — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T23:14:25-06:00
  - VP.Cascade::matchDesc_nil — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:14:25-06:00
  - VP.Cascade::spec_append — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:14:40-06:00
  - VP.Cascade::spec_univ — f2-r2 a1 variant n on Abraham at 2026-12-16T23:17:24-06:00
  - VP.Tree::push_length — f2-r2 a1 variant n-intro on isaac-fleet at 2026-12-16T23:20:06-06:00
  - VP.Tls::step_closed — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T23:22:34-06:00
  - VP.Tls::alert_closes — f2-r2 a1 variant n on Abraham at 2026-12-16T23:22:46-06:00
  - VP.Tls::bad_sig_closes — f2-r2 a1 variant n on Abraham at 2026-12-16T23:23:04-06:00
  - VP.Tls::bad_mac_closes — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:23:04-06:00
  - VP.FocusBack::visit_size — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:28:22-06:00
  - VP.FocusBack::back_after_visit_save — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:28:30-06:00
  - VP.FocusBack::save_page — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:28:49-06:00
  - VP.Str::eqIgnoreCase_trans — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:33:55-06:00
  - VP.Str::words_ws — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:35:23-06:00
  - VP.InlineBlock::lineW_append — f2-r2 a1 variant n-intro on Abraham at 2026-12-16T23:38:58-06:00
  - VP.TlsRecord::seqs_append — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:45:21-06:00
  - VP.LbPairs::pair_hard — f2-r2 a1 variant n on Abraham at 2026-12-16T23:54:14-06:00
  - VP.LbPairs::pair_crlf — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:54:14-06:00
  - VP.LbPairs::pair_glue — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:54:23-06:00
  - VP.LbPairs::pair_alnum — f2-r2 a1 variant n on isaac-fleet at 2026-12-16T23:54:31-06:00
  - VP.Buf::getU32_putU32 — f2-r2 a2 variant n-intro on Abraham at 2026-12-16T23:59:18-06:00
  - VP.Url::resolve_absolute — f2-r2 a2 variant n on isaac-fleet at 2026-12-17T00:09:52-06:00
  - VP.Headers::getAll_add — f2-r2 a2 variant n-intro on Abraham at 2026-12-17T00:12:27-06:00
  - VP.Headers::get_getAll — f2-r2 a2 variant n-intro on Abraham at 2026-12-17T00:12:38-06:00
  - VP.Chunked::encode_nil — f2-r2 a2 variant n on Abraham at 2026-12-17T00:15:12-06:00
  - VP.Redirect::nextMethod_get — f2-r2 a2 variant n-intro on Abraham at 2026-12-17T00:18:13-06:00
  - VP.Cookie::pathMatch_refl — f2-r2 a2 variant n on isaac-fleet at 2026-12-17T00:20:36-06:00
  - VP.Cookie::domainMatch_sub — f2-r2 a2 variant n on Abraham at 2026-12-17T00:20:43-06:00
  - VP.Cookie::sameKey_refl — f2-r2 a2 variant n on isaac-fleet at 2026-12-17T00:20:43-06:00
  - VP.Cookie::forRequest_sublist — f2-r2 a2 variant n-intro on isaac-fleet at 2026-12-17T00:25:35-06:00
  - VP.Select::selectAll_selected — f2-r2 a2 variant n on isaac-fleet at 2026-12-17T00:30:50-06:00
  - VP.Cascade::cascade_nil — f2-r2 a2 variant n-intro on isaac-fleet at 2026-12-17T00:35:55-06:00
  - VP.Tls::run_append — f2-r2 a2 variant n-intro on isaac-fleet at 2026-12-17T00:40:14-06:00
  - VP.FocusBack::visit_clears_fwd — f2-r2 a2 variant n on isaac-fleet at 2026-12-17T00:44:54-06:00
  - VP.FocusBack::restore_saved — f2-r2 a2 variant n on Abraham at 2026-12-17T00:45:07-06:00
  - VP.Mime::parse_upper_html — f2-r2 a2 variant n-intro on Abraham at 2026-12-17T00:54:11-06:00
  - VP.Cache::insert_cap — f2-r2 a2 variant n on isaac-fleet at 2026-12-17T00:55:44-06:00
  - VP.BidiW::implicit_L_even — f2-r2 a2 variant n on Abraham at 2026-12-17T01:04:38-06:00
  - VP.LbPairs::pair_open — f2-r2 a2 variant n on isaac-fleet at 2026-12-17T01:06:08-06:00
  - VP.Utf8::encode_append — f2-r2 a3 variant n-intro on Abraham at 2026-12-17T01:08:19-06:00
  - VP.Buf::getLE32_putLE32 — f2-r2 a3 variant n-intro on Abraham at 2026-12-17T01:13:25-06:00
  - VP.Buf::slice_all — f2-r2 a3 variant n on isaac-fleet at 2026-12-17T01:13:44-06:00
  - VP.Headers::getAll_set — f2-r2 a3 variant n-intro on Abraham at 2026-12-17T01:23:27-06:00
  - VP.Chunked::readHex_nonhex — f2-r2 a3 variant n-intro on Abraham at 2026-12-17T01:23:58-06:00
  - VP.Chunked::lengthBody_append — f2-r2 a3 variant n on isaac-fleet at 2026-12-17T01:28:10-06:00
  - VP.Cookie::forRequest_live — f2-r2 a3 variant n-intro on Abraham at 2026-12-17T01:35:24-06:00
  - VP.Cookie::evict_idem — f2-r2 a3 variant n-intro on Abraham at 2026-12-17T01:35:37-06:00
  - VP.TextArea::rowCol_zero — f2-r2 a3 variant n on Abraham at 2026-12-17T01:38:40-06:00
  - VP.Select::paste_wf — f2-r2 a3 variant n on isaac-fleet at 2026-12-17T01:40:44-06:00
  - VP.Wrap::wrap_nil — f2-r2 a3 variant n-intro on Abraham at 2026-12-17T01:42:35-06:00
  - VP.Tls::handshake_connects — f2-r2 a3 variant n on isaac-fleet at 2026-12-17T01:51:55-06:00
  - VP.Scroll::home_y — f2-r2 a3 variant n on Abraham at 2026-12-17T01:54:40-06:00
  - VP.FocusBack::restore_shrunk — f2-r2 a3 variant n on Abraham at 2026-12-17T01:57:48-06:00
  - VP.LbPairs::pair_zw — f2-r2 a3 variant n on Abraham at 2026-12-17T02:27:43-06:00
  - VP.Buf::putU16_bytes — f2-r2 a4 variant n-intro on Abraham at 2026-12-17T02:37:31-06:00
  - VP.Buf::putU16_length — f2-r2 a4 variant n on isaac-fleet at 2026-12-17T02:37:39-06:00
  - VP.Url::effPort_default — f2-r2 a4 variant n on Abraham at 2026-12-17T02:44:36-06:00
  - VP.FormCtl::toggle_other — f2-r2 a4 variant n-intro on Abraham at 2026-12-17T02:58:58-06:00
  - VP.FormCtl::pick_checked — f2-r2 a4 variant n on Abraham at 2026-12-17T02:59:05-06:00
  - VP.FormCtl::entries_text — f2-r2 a4 variant n-intro on Abraham at 2026-12-17T03:01:55-06:00
  - VP.Cascade::matchCompound_nil — f2-r2 a4 variant n-intro on isaac-fleet at 2026-12-17T03:09:34-06:00
  - VP.Tree::build_nil — f2-r2 a4 variant n on isaac-fleet at 2026-12-17T03:12:22-06:00
  - VP.Bidi::revRuns_low — f2-r2 a4 variant n-intro on Abraham at 2026-12-17T03:18:48-06:00
  - VP.Str::eqIgnoreCase_refl — f2-r2 a4 variant n on isaac-fleet at 2026-12-17T03:23:41-06:00
  - VP.Headers::serialize_append — f2-r2 a5 variant n-intro on isaac-fleet at 2026-12-17T03:52:03-06:00
  - VP.Tls::appData_before_connected — f2-r2 a5 variant n-intro on Abraham at 2026-12-17T04:20:14-06:00
  - VP.Scroll::scrollUp_mono — f2-r2 a5 variant n on Abraham at 2026-12-17T04:22:43-06:00

## 4. What the two checker slots verified
- Check runs (every variant): {'isaac-fleet': 903, 'Abraham': 1236} — total 2139; kernel accepts by host: {'Abraham': 49, 'isaac-fleet': 46}.
- Candidates with a final verdict: 1418; accepted 95, rejected 1322, other 1.
- Independent re-check at readout on Abraham: 95/95 proved files re-hash to their receipt and re-elaborate with the pinned lean 4.36.0 without sorry or error. Failures: none.
