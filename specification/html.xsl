<?xml version="1.0" encoding="UTF-8"?>
<!--
  Turns the Detour specification into a single HTML page.

  Chapters and sections are numbered in document order, and the page starts with a table of
  contents. Every nonterminal links to its production, and every cross-reference to its
  chapter or section, by number and title. A nonterminal without a production, a reference to
  an id that doesn't exist, or a name or id defined twice stops the build with a message, so
  the published page never has broken links.

  The vocabulary is described in schema.rng. This is XSLT 1.0, which xsltproc implements.
-->
<xsl:stylesheet version="1.0" xmlns:xsl="http://www.w3.org/1999/XSL/Transform">

  <xsl:output method="html" encoding="UTF-8" indent="no"/>

  <xsl:key name="division" match="chapter | section" use="@id"/>
  <xsl:key name="production" match="production" use="@name"/>

  <!-- The page. -->

  <xsl:template match="/specification">
    <xsl:apply-templates select="//chapter | //section | //production" mode="check"/>

    <xsl:text disable-output-escaping="yes">&lt;!DOCTYPE html&gt;&#10;</xsl:text>
    <html lang="en">
      <head>
        <meta charset="utf-8"/>
        <meta name="viewport" content="width=device-width, initial-scale=1"/>
        <title><xsl:value-of select="title"/></title>
        <style><xsl:call-template name="style"/></style>
      </head>
      <body>
        <header>
          <h1><xsl:value-of select="title"/></h1>
          <xsl:apply-templates select="*[not(self::title or self::chapter)]"/>
        </header>
        <nav>
          <h2>Contents</h2>
          <ol>
            <xsl:apply-templates select="chapter" mode="contents"/>
          </ol>
        </nav>
        <main>
          <xsl:apply-templates select="chapter"/>
        </main>
      </body>
    </html>
  </xsl:template>

  <!-- Each name and id must be defined once. -->

  <xsl:template match="chapter | section" mode="check">
    <xsl:if test="count(key('division', @id)) &gt; 1">
      <xsl:message terminate="yes">
        <xsl:text>the id `</xsl:text>
        <xsl:value-of select="@id"/>
        <xsl:text>` is used more than once</xsl:text>
      </xsl:message>
    </xsl:if>
  </xsl:template>

  <xsl:template match="production" mode="check">
    <xsl:if test="count(key('production', @name)) &gt; 1">
      <xsl:message terminate="yes">
        <xsl:text>there is more than one production for `</xsl:text>
        <xsl:value-of select="@name"/>
        <xsl:text>`</xsl:text>
      </xsl:message>
    </xsl:if>
  </xsl:template>

  <!-- The table of contents. -->

  <xsl:template match="chapter | section" mode="contents">
    <li>
      <a href="#{@id}">
        <xsl:call-template name="number"/>
        <xsl:text> </xsl:text>
        <xsl:apply-templates select="title/node()"/>
      </a>
      <xsl:if test="section">
        <ol>
          <xsl:apply-templates select="section" mode="contents"/>
        </ol>
      </xsl:if>
    </li>
  </xsl:template>

  <!-- Chapters and sections, with headings one level deeper for each level of nesting. -->

  <xsl:template match="chapter | section">
    <xsl:variable name="level"
                  select="count(ancestor-or-self::chapter | ancestor-or-self::section) + 1"/>
    <section id="{@id}">
      <xsl:element name="h{$level}">
        <span class="number">
          <xsl:call-template name="number"/>
        </span>
        <xsl:text> </xsl:text>
        <xsl:apply-templates select="title/node()"/>
      </xsl:element>
      <xsl:apply-templates select="*[not(self::title)]"/>
    </section>
  </xsl:template>

  <xsl:template name="number">
    <xsl:number level="multiple" count="chapter | section" format="1.1"/>
  </xsl:template>

  <!-- Blocks. -->

  <xsl:template match="p">
    <p><xsl:apply-templates/></p>
  </xsl:template>

  <xsl:template match="list">
    <ul><xsl:apply-templates/></ul>
  </xsl:template>

  <xsl:template match="item">
    <li><xsl:apply-templates/></li>
  </xsl:template>

  <xsl:template match="note">
    <aside class="note">
      <p class="label">Note</p>
      <xsl:apply-templates/>
    </aside>
  </xsl:template>

  <xsl:template match="example">
    <div class="example">
      <xsl:if test="@valid = 'no'">
        <xsl:attribute name="class">example invalid</xsl:attribute>
        <p class="label">Not valid Detour</p>
      </xsl:if>
      <pre><code>
        <xsl:call-template name="trim">
          <xsl:with-param name="text" select="."/>
        </xsl:call-template>
      </code></pre>
    </div>
  </xsl:template>

  <xsl:template match="table">
    <table class="data">
      <thead>
        <tr>
          <xsl:for-each select="head/cell">
            <th><xsl:apply-templates/></th>
          </xsl:for-each>
        </tr>
      </thead>
      <tbody>
        <xsl:for-each select="row">
          <tr>
            <xsl:for-each select="cell">
              <td><xsl:apply-templates/></td>
            </xsl:for-each>
          </tr>
        </xsl:for-each>
      </tbody>
    </table>
  </xsl:template>

  <xsl:template match="grammar">
    <table class="grammar">
      <xsl:for-each select="production">
        <tr id="production-{@name}">
          <td class="defined"><var><xsl:value-of select="@name"/></var></td>
          <td class="is">::=</td>
          <td><xsl:apply-templates/></td>
        </tr>
      </xsl:for-each>
    </table>
  </xsl:template>

  <!-- Inline markup. -->

  <xsl:template match="code">
    <code><xsl:value-of select="."/></code>
  </xsl:template>

  <xsl:template match="em">
    <em><xsl:apply-templates/></em>
  </xsl:template>

  <xsl:template match="term">
    <dfn><xsl:apply-templates/></dfn>
  </xsl:template>

  <xsl:template match="var">
    <var><xsl:value-of select="."/></var>
  </xsl:template>

  <xsl:template match="link">
    <a href="{@href}"><xsl:apply-templates/></a>
  </xsl:template>

  <xsl:template match="t">
    <code class="terminal"><xsl:value-of select="."/></code>
  </xsl:template>

  <xsl:template match="prose">
    <span class="prose">⟨<xsl:apply-templates/>⟩</span>
  </xsl:template>

  <xsl:template match="nt">
    <xsl:if test="not(key('production', .))">
      <xsl:message terminate="yes">
        <xsl:text>`</xsl:text>
        <xsl:value-of select="."/>
        <xsl:text>` is used but has no production</xsl:text>
      </xsl:message>
    </xsl:if>
    <a class="nonterminal" href="#production-{.}"><var><xsl:value-of select="."/></var></a>
  </xsl:template>

  <xsl:template match="ref">
    <xsl:variable name="target" select="key('division', @to)"/>
    <xsl:if test="not($target)">
      <xsl:message terminate="yes">
        <xsl:text>there is nothing with the id `</xsl:text>
        <xsl:value-of select="@to"/>
        <xsl:text>` to refer to</xsl:text>
      </xsl:message>
    </xsl:if>
    <a href="#{@to}">
      <xsl:for-each select="$target">
        <xsl:call-template name="number"/>
        <xsl:text>, </xsl:text>
        <xsl:apply-templates select="title/node()"/>
      </xsl:for-each>
    </a>
  </xsl:template>

  <!--
    An example as written, without the line break after its opening tag and the line breaks
    and spaces before its closing tag, so that examples can be written on lines of their own.
  -->
  <xsl:template name="trim">
    <xsl:param name="text"/>
    <xsl:variable name="start">
      <xsl:choose>
        <xsl:when test="starts-with($text, '&#10;')">
          <xsl:value-of select="substring($text, 2)"/>
        </xsl:when>
        <xsl:otherwise>
          <xsl:value-of select="$text"/>
        </xsl:otherwise>
      </xsl:choose>
    </xsl:variable>
    <xsl:call-template name="trim-end">
      <xsl:with-param name="text" select="$start"/>
    </xsl:call-template>
  </xsl:template>

  <xsl:template name="trim-end">
    <xsl:param name="text"/>
    <xsl:variable name="last" select="substring($text, string-length($text))"/>
    <xsl:choose>
      <xsl:when test="$last = ' ' or $last = '&#10;'">
        <xsl:call-template name="trim-end">
          <xsl:with-param name="text" select="substring($text, 1, string-length($text) - 1)"/>
        </xsl:call-template>
      </xsl:when>
      <xsl:otherwise>
        <xsl:value-of select="$text"/>
      </xsl:otherwise>
    </xsl:choose>
  </xsl:template>

  <!-- The page's look, in both light and dark mode. -->

  <xsl:template name="style">
    :root {
      color-scheme: light dark;
      --text: #1d1d1f;
      --muted: #5f6368;
      --background: #ffffff;
      --surface: #f4f4f6;
      --rule: #d8d8de;
      --accent: #2f5fb3;
      --terminal: #8a3c00;
      --invalid: #b3261e;
    }
    @media (prefers-color-scheme: dark) {
      :root {
        --text: #e8e8ea;
        --muted: #a0a4ab;
        --background: #16171a;
        --surface: #22242a;
        --rule: #3a3d45;
        --accent: #8ab4f8;
        --terminal: #f0a868;
        --invalid: #f28b82;
      }
    }
    body {
      margin: 0 auto;
      max-width: 46rem;
      padding: 2rem 1rem 4rem;
      background: var(--background);
      color: var(--text);
      font: 1rem/1.6 system-ui, -apple-system, "Segoe UI", sans-serif;
    }
    h1 { font-size: 2.2rem; margin-bottom: 0.5rem; }
    h2 { margin-top: 3rem; border-bottom: 1px solid var(--rule); padding-bottom: 0.3rem; }
    h3 { margin-top: 2rem; }
    .number { color: var(--muted); }
    a { color: var(--accent); text-decoration: none; }
    a:hover { text-decoration: underline; }
    nav ol { list-style: none; padding-left: 0; }
    nav ol ol { padding-left: 1.4rem; }
    nav li { margin: 0.15rem 0; }
    code, pre, var { font-family: ui-monospace, "SF Mono", Menlo, Consolas, monospace; }
    code { font-size: 0.92em; }
    var { font-style: italic; }
    dfn { font-style: italic; font-weight: 600; }
    pre {
      background: var(--surface);
      border-radius: 6px;
      padding: 0.8rem 1rem;
      overflow-x: auto;
      line-height: 1.45;
    }
    .example { margin: 1rem 0; }
    .example pre { margin: 0; }
    .invalid pre { border-left: 3px solid var(--invalid); }
    .label {
      margin: 0 0 0.3rem;
      font-size: 0.8rem;
      font-weight: 600;
      text-transform: uppercase;
      letter-spacing: 0.04em;
      color: var(--muted);
    }
    .invalid .label { color: var(--invalid); }
    .note {
      margin: 1.2rem 0;
      padding: 0.6rem 1rem;
      border-left: 3px solid var(--rule);
      color: var(--muted);
    }
    table { border-collapse: collapse; margin: 1rem 0; }
    table.data th, table.data td {
      text-align: left;
      vertical-align: top;
      padding: 0.3rem 0.8rem 0.3rem 0;
      border-bottom: 1px solid var(--rule);
    }
    table.grammar {
      background: var(--surface);
      border-radius: 6px;
      padding: 0.6rem 1rem;
      display: block;
      overflow-x: auto;
    }
    table.grammar td { padding: 0.15rem 0.5rem 0.15rem 0; vertical-align: baseline; }
    table.grammar .defined { white-space: nowrap; }
    table.grammar .is { color: var(--muted); }
    table.grammar tr:target { outline: 2px solid var(--accent); }
    .terminal {
      color: var(--terminal);
      border: 1px solid var(--rule);
      border-radius: 3px;
      padding: 0 0.25em;
      white-space: pre;
    }
    .prose { font-style: italic; color: var(--muted); }
    .nonterminal var { color: var(--text); }
  </xsl:template>

</xsl:stylesheet>
