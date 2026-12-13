# Design

Terminal review console, not a terminal skin over a dashboard. One active claim;
its worksheet stays in place as j/k moves the claim cursor. Decision commands
show changes beside the original recorded state, never on top of it.

- Phosphor paper #f5f7f8, graphite #1e2d38, slate #435968, steel #748a99,
  blue ink #16466c, warning oxide #862f26.
- System monospace throughout: 14 px command keys and table, 15 px prose,
  22 px active claim, 26 px project title. Prose measure 68ch.

    + fva / review             snapshot state +
    | subject / snapshot proof facts           |
    + [j] Next [k] Prev [a] Accept ... [e] Export+
    | claims / pending  | current claim        |
    | > sumTo           | proof / review       |
    |   clamp           | claim / examples     |
    |   gcd             | Lean [expand]        |
    |                   | decision / note      |
    +------------------------------------------+

- Bold element = graphite command band: every key is a real control, not a
  decorative hint. The band is sticky on desktop; narrow view stacks, with no
  sticky element eating the worksheet.
- Cursor, not cards: a command queue, selected row, worksheet, and one keyboard
  focus ring. Shortcuts only while the console has focus, never while editing.
- Project/claim evidence stays beside the decision but secondary to meaning;
  recorded state and local draft remain distinct. Receipt is an explicit export.
- Premise test: replace dashboard counts with queue status, global floating
  buttons with one command band, generic tabs with a single active claim, and
  colored pills with text + cursor. Keep native buttons/details for Tab users.
